import Erdos708.MultipleCounts
import Erdos708.Deficit
import Erdos708.WeightedStabilityProof
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

namespace Erdos708
open Finset

/-- Points of a bank that satisfy a Boolean function of divisibility tests. -/
def booleanBank {k : ℕ} (d : Fin k → ℕ) (F : (Fin k → Bool) → Bool)
    (s M : ℕ) : Finset ℕ :=
  (window s M).filter (fun b => F (fun i => decide (d i ∣ b)) = true)

private theorem booleanBank_count_succ {k : ℕ} (d : Fin (k+1) → ℕ)
    (F : (Fin (k+1) → Bool) → Bool) (s M q : ℕ) :
    (countLevel (booleanBank d F s M) q : ℤ) =
      (countLevel (booleanBank (fun i => d i.succ) (fun v => F (Fin.cons false v)) s M) q : ℤ) +
      (countLevel (booleanBank (fun i => d i.succ) (fun v => F (Fin.cons true v)) s M) (q.lcm (d 0)) : ℤ) -
      (countLevel (booleanBank (fun i => d i.succ) (fun v => F (Fin.cons false v)) s M) (q.lcm (d 0)) : ℤ) := by
  classical
  simp only [countLevel, booleanBank, filter_filter, ← sum_boole, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro b hb
  have eq : (fun i : Fin (k+1) => decide (d i ∣ b)) =
      Fin.cons (decide (d 0 ∣ b)) (fun i : Fin k => decide (d i.succ ∣ b)) := by
    funext i
    exact Fin.cases (by simp) (fun j => by simp) i
  by_cases hq : q ∣ b <;> by_cases hd : d 0 ∣ b <;>
    simp [Nat.lcm_dvd_iff,eq,hq,hd]

/-- The overlap-sensitive discrepancy is at most 3^k, even with a
further divisibility condition. Splitting on the first test gives
three smaller discrepancies, with the joint modulus supplied by lcm. -/
theorem booleanBank_count_discrepancy (k : ℕ) (d : Fin k → ℕ)
    (F : (Fin k → Bool) → Bool) (s t M q : ℕ) :
    |(countLevel (booleanBank d F s M) q : ℤ) -
      (countLevel (booleanBank d F t M) q : ℤ)| ≤ (3 : ℤ)^k := by
  induction k generalizing q with
  | zero =>
    have profile (b : ℕ) : (fun i : Fin 0 => decide (d i ∣ b)) = Fin.elim0 := by
      funext i
      exact Fin.elim0 i
    simp only [booleanBank, profile, pow_zero]
    cases hf : F Fin.elim0
    · simp [hf,countLevel]
    by_cases qp : 0 < q
    · simp [hf]
      have ⟨slo,shi⟩ := countLevel_window_error s M q qp
      have ⟨tlo,thi⟩ := countLevel_window_error t M q qp
      exact abs_le.mpr ⟨by omega,by omega⟩
    · have qz : q = 0 := by omega
      have empty (u : ℕ) : (window u M).filter (fun b => q ∣ b) = ∅ := by
        rw [qz]
        apply filter_eq_empty_iff.mpr
        intro b hb h
        have := (mem_Ioc.mp hb).1
        simp at h
        omega
      simp [hf,countLevel,empty]
  | succ k ih =>
    rw [booleanBank_count_succ,booleanBank_count_succ]
    have a := ih (fun i => d i.succ) (fun v => F (Fin.cons false v)) q
    have b := ih (fun i => d i.succ) (fun v => F (Fin.cons true v)) (q.lcm (d 0))
    have c := ih (fun i => d i.succ) (fun v => F (Fin.cons false v)) (q.lcm (d 0))
    rw [abs_le] at a b c ⊢
    rw [pow_succ]
    omega

/-- The Boolean source family has a cover in every positive shifted
bank, with one discrepancy budget per prime plus the cardinality error. -/
theorem H_le_booleanBank (k : ℕ) (d : Fin k → ℕ)
    (F : (Fin k → Bool) → Bool) (s M : ℕ) :
    H M (booleanBank d F 0 M) (window s M) ≤
      (booleanBank d F 0 M).card + (3 : ℕ)^k*(1+(primesTo M).card) := by
  let A := booleanBank d F 0 M
  let B := booleanBank d F s M
  have bs : B ⊆ window s M := filter_subset _ _
  have ha (a : ℕ) (ha : a ∈ A) : 0 < a ∧ a ≤ M := by
    simpa [Nat.zero_add] using mem_Ioc.mp (mem_filter.mp ha).1
  have error (q : ℕ) : countLevel A q ≤ countLevel B q + (3 : ℕ)^k := by
    have e := (abs_le.mp (booleanBank_count_discrepancy k d F 0 s M q)).2
    have v : ((countLevel A q : ℤ) - countLevel B q) ≤ ((3 : ℕ)^k : ℤ) := by
      simpa only [A,B,Nat.cast_pow,Nat.cast_ofNat] using e
    omega
  have cardB : B.card ≤ A.card + (3 : ℕ)^k := by
    have e := (abs_le.mp (booleanBank_count_discrepancy k d F s 0 M 1)).2
    have v : (B.card : ℤ) - A.card ≤ ((3 : ℕ)^k : ℤ) := by
      simpa [A,B,countLevel] using e
    omega
  have upp : H M A (window s M) ≤ B.card + ∑ p ∈ primesTo M,
      (exponentsTo M p).sup (fun j => countLevel A (p^j)-countLevel B (p^j)) := by
    rw [H_deficit_formula A M s ha]
    exact Nat.sInf_le (show _ ∈ _ from ⟨B,bs,rfl⟩)
  refine upp.trans ?_
  have sumBound :
      (∑ p ∈ primesTo M, (exponentsTo M p).sup (fun j =>
        countLevel A (p^j)-countLevel B (p^j))) ≤ (primesTo M).card * (3 : ℕ)^k := by
    rw [← Nat.nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    exact Finset.sup_le fun j _ => (Nat.sub_le_iff_le_add.mpr (by simpa [Nat.add_comm] using error (p^j)))
  calc
    _ ≤ A.card + 3^k + (primesTo M).card * 3^k := Nat.add_le_add cardB sumBound
    _ = _ := by ring

/-- Taking the supremum over prices preserves the weak dual bound. -/
theorem weightedOptimum_le_tau (A P : Finset ℕ) (M s : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    weightedOptimum A (window s M) P ≤ tau A (window s M) := by
  unfold weightedOptimum
  apply csSup_le
  · exact ⟨0,fun _ => 0,by simp,by simp [objective,load]⟩
  · rintro q ⟨w,weights,rfl⟩
    exact weighted_objective_le_tau A M s P w bounds (fun p hp => (weights p hp).1)

/-- Finite bound for the weighted optimum when all but m source
entries lie in a Boolean combination of divisibility tests. -/
theorem weightedOptimum_le_booleanBank (A P : Finset ℕ) (k : ℕ) (d : Fin k → ℕ)
    (F : (Fin k → Bool) → Bool) (s M : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (half : 2*A.card ≤ M)
    (primes : ∀ p ∈ P, p.Prime) (rangeP : ∀ p ∈ P, p ≤ M) :
    let B := booleanBank d F 0 M
    weightedOptimum A (window s M) P ≤
      (B.card : ℝ) + (3 : ℝ)^k*(1+(primesTo M).card) +
        (64/Real.log (3/2))*Real.sqrt (((A \ B).card : ℝ)*M) := by
  dsimp only
  let B := booleanBank d F 0 M
  let I := window s M
  let K : ℝ := (B.card : ℝ) + (3 : ℝ)^k*(1+(primesTo M).card)
  have bBounds (b : ℕ) (hb : b ∈ B) : 0 < b ∧ b ≤ M := by
    simpa using mem_Ioc.mp (mem_filter.mp hb).1
  have costN := (tau_le_H s bBounds).trans (H_le_booleanBank k d F s M)
  have cost : (tau B I : ℝ) ≤ K := by dsimp [K,I,B]; exact_mod_cast costN
  by_cases nonempty : (A \ B).Nonempty
  · exact (weighted_stability_sqrt A B P M s bounds bBounds half nonempty primes rangeP).trans
      (add_le_add_right ((weightedOptimum_le_tau B P M s bBounds).trans cost) _)
  · have empty : A \ B = ∅ := not_nonempty_iff_eq_empty.mp nonempty
    have step : weightedOptimum A I P ≤ (tau B I : ℝ) := by
      unfold weightedOptimum
      apply csSup_le
      · exact ⟨0,fun _ => 0,by simp,by simp [objective,load]⟩
      · rintro q ⟨w,weights,rfl⟩
        let X := load P (fun (b : ℕ) p => (b.factorization p : ℝ)) w
        have compare := objective_le_objective_add_deleted A B I X (fun b _ =>
          sum_nonneg (fun p hp => mul_nonneg (weights p hp).1 (Nat.cast_nonneg _)))
        rw [empty,sum_empty,add_zero] at compare
        exact compare.trans (weighted_objective_le_tau B M s P w bBounds (fun p hp => (weights p hp).1))
    exact (step.trans cost).trans (le_add_of_nonneg_right (by positivity : 0 ≤
      (64/Real.log (3/2))*Real.sqrt (((A \ B).card : ℝ)*M)))

/-- The normalized square-root error vanishes for sublinear omissions
and a bank of at most linear size. -/
theorem normalized_deletion_error_tendsto_zero {ι : Type*} {l : Filter ι}
    (m M n : ι → ℝ) (D : ℝ)
    (hn : ∀ i, 0 < n i) (hm : ∀ i, 0 ≤ m i) (hM : ∀ i, 0 ≤ M i)
    (linear : ∀ i, M i / n i ≤ D)
    (small : Filter.Tendsto (fun i => m i / n i) l (nhds 0)) :
    Filter.Tendsto (fun i => Real.sqrt (m i * M i) / n i) l (nhds 0) := by
  have upper : Filter.Tendsto (fun i => Real.sqrt (D*(m i / n i))) l (nhds 0) := by
    simpa using (small.const_mul D).sqrt
  apply Filter.Tendsto.squeeze tendsto_const_nhds upper
  · intro i
    exact div_nonneg (Real.sqrt_nonneg _) (hn i).le
  · intro i
    have eq : Real.sqrt (m i * M i) / n i = Real.sqrt ((m i/n i)*(M i/n i)) := by
      rw [div_mul_div_comm, ← pow_two, Real.sqrt_div (mul_nonneg (hm i) (hM i)),
        Real.sqrt_sq (hn i).le]
    change Real.sqrt (m i * M i) / n i ≤ Real.sqrt (D*(m i/n i))
    rw [eq,mul_comm D]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (linear i)
      (div_nonneg (hm i) (hn i).le))

end Erdos708
