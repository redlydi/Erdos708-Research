import Erdos708.MultipleCounts
import Mathlib.Algebra.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Erdos708
open Finset

/-- The normalized multiple count of the canonical bank differs from
the reciprocal of the modulus by at most one divided by the bank size. -/
theorem canonical_multiple_density (M q : ℕ) (mp : 0 < M) (qp : 0 < q) :
    1/(q : ℝ)-1/(M : ℝ) ≤ (countLevel (window 0 M) q : ℝ)/M ∧
    (countLevel (window 0 M) q : ℝ)/M ≤ 1/(q : ℝ) := by
  have mr : (0 : ℝ) < M := by exact_mod_cast mp
  have qr : (0 : ℝ) < q := by exact_mod_cast qp
  have eq : countLevel (window 0 M) q = M/q := by simp [countLevel_window _ _ _ qp]
  rw [eq]
  have hi : (M/q : ℕ)*q ≤ M := Nat.div_mul_le_self M q
  have lo : M < ((M/q : ℕ)+1)*q := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ M qp
  have hr : ((M/q : ℕ) : ℝ)*q ≤ M := by exact_mod_cast hi
  have lr : (M : ℝ) < (((M/q : ℕ) : ℝ)+1)*q := by exact_mod_cast lo
  have u := (le_div_iff₀ qr).mpr hr
  have l := (div_lt_iff₀ qr).mpr lr
  have eqn : (1/(q : ℝ)-1/(M : ℝ))*M = (M : ℝ)/q-1 := by
    field_simp [mr.ne',qr.ne']; ring
  constructor
  · apply (le_div_iff₀ mr).mpr
    rw [eqn]
    linarith only [l]
  · exact (div_le_div_of_nonneg_right u mr.le).trans_eq (by field_simp [mr.ne',qr.ne']; ring)

/-- Different prime bases give an exact product modulus for the joint
layer count used in the mixed valuation moment. -/
theorem canonical_distinct_prime_power_count (M p r j k : ℕ)
    (pp : p.Prime) (rp : r.Prime) (ne : p ≠ r) :
    ((window 0 M).filter (fun b => p^j ∣ b ∧ r^k ∣ b)).card = M/(p^j*r^k) := by
  have cop := ((Nat.coprime_primes pp rp).mpr ne).pow j k
  have eq : (window 0 M).filter (fun b => p^j ∣ b ∧ r^k ∣ b) =
      (window 0 M).filter (fun b => p^j*r^k ∣ b) := by
    ext b
    simp only [mem_filter]
    exact and_congr_right fun _ =>
      ⟨fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2, fun h =>
       ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩⟩
  rw [eq]
  change countLevel (window 0 M) _ = _
  simp [countLevel_window _ _ _ (Nat.mul_pos (pow_pos pp.pos _) (pow_pos rp.pos _))]

/-- Express a valuation as the sum of its positive layer indicators. -/
theorem valuation_layer_sum (b p J : ℕ) (bp : b ≠ 0) (pp : p.Prime)
    (cap : b.factorization p ≤ J) :
    (b.factorization p : ℝ) = ∑ j ∈ Icc 1 J, if p^j ∣ b then 1 else 0 := by
  rw [← sum_filter]
  have eq : (Icc 1 J).filter (fun j => p^j ∣ b) = Icc 1 (b.factorization p) := by
    ext j
    simp only [mem_filter,mem_Icc,pp.pow_dvd_iff_le_factorization bp]
    omega
  rw [eq]
  simp

/-- For distinct primes the canonical-bank cross moment is bounded by
the product of the two finite reciprocal-power sums. -/
theorem canonical_valuation_cross_moment (M p r J K : ℕ)
    (mp : 0 < M) (pp : p.Prime) (rp : r.Prime) (ne : p ≠ r)
    (pc : ∀ b ∈ window 0 M, b.factorization p ≤ J)
    (rc : ∀ b ∈ window 0 M, b.factorization r ≤ K) :
    (∑ b ∈ window 0 M, (b.factorization p : ℝ) * b.factorization r)/M ≤
      (∑ j ∈ Icc 1 J, 1/(p : ℝ)^j) * ∑ k ∈ Icc 1 K, 1/(r : ℝ)^k := by
  let V := window 0 M
  let f := fun j b => if p^j ∣ b then (1 : ℝ) else 0
  let g := fun k b => if r^k ∣ b then (1 : ℝ) else 0
  have eq : (∑ b ∈ V, (b.factorization p : ℝ) * b.factorization r) =
      ∑ j ∈ Icc 1 J, ∑ k ∈ Icc 1 K, ∑ b ∈ V, f j b * g k b := by
    calc
      _ = ∑ b ∈ V, ∑ j ∈ Icc 1 J, ∑ k ∈ Icc 1 K, f j b * g k b := by
        apply sum_congr rfl
        intro b hb
        have bp := (mem_Ioc.mp hb).1.ne'
        rw [valuation_layer_sum b p J bp pp (pc b hb),
          valuation_layer_sum b r K bp rp (rc b hb), sum_mul_sum]
      _ = _ := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_comm
  rw [eq, sum_mul_sum]
  simp only [div_eq_mul_inv, sum_mul]
  apply sum_le_sum
  intro j hj
  simp only [← sum_mul]
  rw [sum_mul]
  apply sum_le_sum
  intro k hk
  have qpos : 0 < p^j*r^k := Nat.mul_pos (pow_pos pp.pos _) (pow_pos rp.pos _)
  have count : (∑ b ∈ V, f j b * g k b) = (countLevel V (p^j*r^k) : ℝ) := by
    have each (b : ℕ) : f j b * g k b = if p^j ∣ b ∧ r^k ∣ b then 1 else 0 := by
      by_cases h : p^j ∣ b <;> by_cases l : r^k ∣ b <;> simp [f,g,h,l]
    simp_rw [each]
    rw [← sum_filter]
    have joint := canonical_distinct_prime_power_count M p r j k pp rp ne
    have exactM : countLevel V (p^j*r^k) = M/(p^j*r^k) := by
      simp [V,countLevel_window _ _ _ qpos]
    simp only [V,sum_const,nsmul_eq_mul,mul_one,joint,exactM]
  rw [count, ← div_eq_mul_inv]
  exact (canonical_multiple_density M _ mp qpos).2.trans_eq (by push_cast; ring)

/-- The finite geometric sum of reciprocal powers is bounded by
the full geometric series. -/
theorem reciprocal_layers_le (p J : ℕ) (pp : p.Prime) :
    (∑ j ∈ Icc 1 J, 1/(p : ℝ)^j) ≤ 1/((p : ℝ)-1) := by
  have p1 : (1 : ℝ) < p := by exact_mod_cast pp.one_lt
  have hp : (0 : ℝ) < p := zero_lt_one.trans p1
  have r : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ p1
  have bound := geom_sum_Ico_le_of_lt_one (m := 1) (n := J+1) (inv_nonneg.mpr hp.le) r
  have eq : Ico 1 (J+1) = Icc 1 J := by
    ext j
    simp only [mem_Ico,mem_Icc]
    omega
  rw [eq, pow_one] at bound
  simp_rw [inv_pow, ← one_div] at bound
  apply bound.trans_eq
  field_simp [hp.ne', ne_of_gt (sub_pos.mpr p1)]

/-- The distinct-prime cross moment used in the upper second moment
of the weighted load. -/
theorem canonical_valuation_cross_moment_geometric (M p r : ℕ)
    (mp : 0 < M) (pp : p.Prime) (rp : r.Prime) (ne : p ≠ r) :
    (∑ b ∈ window 0 M, (b.factorization p : ℝ) * b.factorization r)/M ≤
      (1/((p : ℝ)-1)) * (1/((r : ℝ)-1)) := by
  let V := window 0 M
  let J := V.sup (fun b => b.factorization p)
  let K := V.sup (fun b => b.factorization r)
  have hp : (1 : ℝ) < p := by exact_mod_cast pp.one_lt
  refine (canonical_valuation_cross_moment M p r J K mp pp rp ne
    (fun _ h => le_sup (f := fun b : ℕ => b.factorization p) h)
    (fun _ h => le_sup (f := fun b : ℕ => b.factorization r) h)).trans ?_
  exact mul_le_mul (reciprocal_layers_le p J pp) (reciprocal_layers_le r K rp)
    (sum_nonneg fun _ _ => by positivity) (div_nonneg zero_le_one (sub_nonneg.mpr hp.le))

/-- The first moment is a finite reciprocal-power sum, up to one floor
loss per layer. -/
theorem canonical_valuation_first_moment (M p J : ℕ) (mp : 0 < M)
    (pp : p.Prime) (cap : ∀ b ∈ window 0 M, b.factorization p ≤ J) :
    (∑ j ∈ Icc 1 J, (1/(p : ℝ)^j-1/(M : ℝ))) ≤
      (∑ b ∈ window 0 M, (b.factorization p : ℝ))/M ∧
    (∑ b ∈ window 0 M, (b.factorization p : ℝ))/M ≤
      ∑ j ∈ Icc 1 J, 1/(p : ℝ)^j := by
  have eq : (∑ b ∈ window 0 M, (b.factorization p : ℝ)) =
      ∑ j ∈ Icc 1 J, (countLevel (window 0 M) (p^j) : ℝ) := by
    calc
      _ = ∑ b ∈ window 0 M, ∑ j ∈ Icc 1 J, if p^j ∣ b then 1 else 0 :=
        sum_congr rfl fun b hb =>
          valuation_layer_sum b p J (mem_Ioc.mp hb).1.ne' pp (cap b hb)
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [← sum_filter]
        simp [countLevel]
  simp only [eq, div_eq_mul_inv, sum_mul]
  constructor <;> apply sum_le_sum <;> intro j hj
  · simpa only [Nat.cast_pow, div_eq_mul_inv] using
      (canonical_multiple_density M (p^j) mp (pow_pos pp.pos j)).1
  · simpa only [Nat.cast_pow, div_eq_mul_inv] using
      (canonical_multiple_density M (p^j) mp (pow_pos pp.pos j)).2

end Erdos708
