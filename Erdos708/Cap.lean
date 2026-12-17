import Erdos708.WeakDual

namespace Erdos708
open Finset
noncomputable section

private theorem telescoping_levels (f : ℕ → ℝ) (n K : ℕ) (bound : n ≤ K) :
    f n - f 0 = ∑ j ∈ range K, if j < n then f (j+1) - f j else 0 := by
  induction K generalizing n with
  | zero => have : n = 0 := by omega
            simp [this]
  | succ K ih =>
    rw [sum_range_succ]
    by_cases h : n ≤ K
    · simp [← ih n h, show ¬ K < n by omega]
    · have eq : n = K+1 := by omega
      subst n
      simp only [Nat.lt_succ_self, if_true]
      have step : ∀ j ∈ range K, (if j < K+1 then f (j+1)-f j else 0) =
          (if j < K then f (j+1)-f j else 0) := by
        intro j hj
        have := mem_range.mp hj
        simp [this, show j < K+1 by omega]
      rw [sum_congr rfl step]
      rw [← ih K le_rfl]
      linarith

/-- For nonnegative coordinate loads, any coordinate exceeding one makes
both sides of the hinge comparison lie on the same linear branch. -/
theorem cap_hinge (P : Finset ℕ) (u : ℕ → ℝ) (pos : ∀ p ∈ P, 0 ≤ u p) :
    max (P.sum u - 1) 0 - max ((∑ p ∈ P, min (u p) 1) - 1) 0 =
      P.sum u - ∑ p ∈ P, min (u p) 1 := by
  by_cases h : ∃ p ∈ P, 1 < u p
  · obtain ⟨p,hp,large⟩ := h
    have le : 1 ≤ ∑ p ∈ P, min (u p) 1 := by
      have := single_le_sum (f := fun i => min (u i) 1)
        (fun i hi => le_min (pos i hi) zero_le_one) hp
      simpa only [min_eq_right large.le] using this
    have larger : 1 ≤ P.sum u := le.trans (sum_le_sum fun _ _ => min_le_left _ _)
    rw [max_eq_left (sub_nonneg.mpr larger), max_eq_left (sub_nonneg.mpr le)]
    linarith
  · have eq : ∑ p ∈ P, min (u p) 1 = P.sum u := by
      apply sum_congr rfl
      intro p hp
      exact min_eq_left (le_of_not_gt (fun e => h ⟨p,hp,e⟩))
    simp [eq]

/-- A monotone coordinate increment has greater total on any dominating
prime-power cover. Used for the excess removed by the cap. -/
theorem monotone_valuation_transfer {A B : Finset ℕ} {M p : ℕ}
    (hp : p.Prime) (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) (hb : ∀ b ∈ B, 0 < b)
    (cov : Covers M A B) (f : ℕ → ℝ) (mono : Monotone f) :
    (∑ a ∈ A, (f (a.factorization p) - f 0)) ≤
      ∑ b ∈ B, (f (b.factorization p) - f 0) := by
  let K := (A ∪ B).sup (fun x => x.factorization p)
  have cutA (a) (h : a ∈ A) : a.factorization p ≤ K :=
    Finset.le_sup (f := fun x => x.factorization p) (mem_union_left B h)
  have cutB (b) (h : b ∈ B) : b.factorization p ≤ K :=
    Finset.le_sup (f := fun x => x.factorization p) (mem_union_right A h)
  have convert (S : Finset ℕ) (pos : ∀ x ∈ S, 0 < x)
      (cut : ∀ x ∈ S, x.factorization p ≤ K) :
      ∑ x ∈ S, (f (x.factorization p) - f 0) =
        ∑ j ∈ range K, (f (j+1)-f j) * (countLevel S (p^(j+1)) : ℝ) := by
    calc
      _ = ∑ x ∈ S, ∑ j ∈ range K, if j < x.factorization p then f (j+1) - f j else 0 :=
        sum_congr rfl fun x hx => telescoping_levels f _ K (cut x hx)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j hj
        simp only [mul_zero, zero_add, countLevel, natCast_card_filter, mul_sum, mul_ite, mul_one]
        apply sum_congr rfl
        intro x hx
        simp only [hp.pow_dvd_iff_le_factorization (pos x hx).ne', Nat.succ_le_iff]
  rw [convert A (fun x hx => (ha x hx).1) cutA, convert B hb cutB]
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (mono (Nat.le_succ j)))
  exact_mod_cast (show countLevel A (p^(j+1)) ≤ countLevel B (p^(j+1)) by
    by_cases small : p^(j+1) ≤ M
    · exact cov p hp (j+1) (by omega) small
    · have eq : A.filter (p^(j+1) ∣ ·) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x hx d
        exact small ((Nat.le_of_dvd (ha _ hx).1 d).trans (ha _ hx).2)
      simp [countLevel, eq])

/-- Full-base capping inequality of Capped prime-power atoms, §2.
There is no bound on the valuations of the target points. -/
theorem objective_le_capped (A : Finset ℕ) (M s : ℕ) (P : Finset ℕ) (z : ℕ → ℝ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (primes : ∀ p ∈ P, p.Prime) (nonneg : ∀ p ∈ P, 0 ≤ z p) :
    objective A (window s M) (fun b => ∑ p ∈ P, z p * (b.factorization p : ℝ)) ≤
    objective A (window s M) (fun b => ∑ p ∈ P, min (z p * (b.factorization p : ℝ)) 1) := by
  let I := window s M
  let u := fun (b p : ℕ) => z p * (b.factorization p : ℝ)
  let X := fun b => P.sum (u b)
  let Z := fun b => ∑ p ∈ P, min (u b p) 1
  let f := fun (p j : ℕ) => max (z p * (j : ℝ) - 1) 0
  have residual (b : ℕ) : X b - Z b = P.sum (fun p => f p (b.factorization p)) := by
    dsimp [X,Z]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    dsimp [u,f]
    simp only [min_def, max_def]
    split_ifs <;> linarith
  have trans : (∑ b ∈ A, (X b - Z b)) ≤ ∑ b ∈ I, (X b - Z b) := by
    simp_rw [residual]
    rw [sum_comm (s := A), sum_comm (s := I)]
    apply sum_le_sum
    intro p hp
    have mono : Monotone (f p) := fun j k le => max_le_max_right _
      (sub_le_sub_right (mul_le_mul_of_nonneg_left (by exact_mod_cast le) (nonneg p hp)) _)
    have h := monotone_valuation_transfer (primes p hp) bounds
      (fun b hb => (Nat.zero_le s).trans_lt (mem_Ioc.mp hb).1)
      (whole_window_covers s bounds) (f p) mono
    have zero : f p 0 = 0 := by simp [f]
    simpa [zero] using h
  have penalty : (∑ b ∈ I, (max (X b-1) 0 - max (Z b-1) 0)) = ∑ b ∈ I, (X b-Z b) :=
    sum_congr rfl fun b _ => cap_hinge P (u b) fun p hp =>
      mul_nonneg (nonneg p hp) (Nat.cast_nonneg _)
  simp only [sum_sub_distrib] at trans penalty
  change objective A I X ≤ objective A I Z
  unfold objective
  linarith

end
end Erdos708
