import Erdos708.DivisorExpansion
import Erdos708.WeightedFirstMoment
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Erdos708
open Finset

/-- Local coefficients of the expansion of x to a valuation. -/
def exponentialLayer (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => x^(n+1) - x^n

private theorem exponentialLayer_nonneg {x : ℝ} (hx : 1 ≤ x) (i : ℕ) :
    0 ≤ exponentialLayer x i := by
  cases i with
  | zero => simp [exponentialLayer]
  | succ i => exact sub_nonneg.mpr (pow_le_pow_right₀ hx (Nat.le_succ i))

private theorem sum_exponentialLayer (x : ℝ) (n : ℕ) :
    (∑ i ∈ range (n+1), exponentialLayer x i) = x^n := by
  induction n with
  | zero => simp [exponentialLayer]
  | succ n ih =>
    rw [sum_range_succ, ih, exponentialLayer]
    ring

/-- The nonnegative local layers telescope to the exponential weight. -/
theorem exponential_layers (b p J : ℕ) (bp : b ≠ 0) (pp : p.Prime)
    (cap : b.factorization p ≤ J) (x : ℝ) :
    (∑ j ∈ range (J+1), if p^j ∣ b then exponentialLayer x j else 0) = x^(b.factorization p) := by
  rw [← sum_filter]
  have eq : (range (J+1)).filter (fun j => p^j ∣ b) = range (b.factorization p+1) := by
    ext j
    simp only [mem_filter, mem_range, pp.pow_dvd_iff_le_factorization bp]
    omega
  rw [eq, sum_exponentialLayer]

/-- At θ = log(3/2), convexity of the exponential gives a uniform secant
bound for a price in [0,1]. -/
theorem exp_price_secant (w : ℝ) (lo : 0 ≤ w) (hi : w ≤ 1) :
    Real.exp (Real.log (3/2) * w) ≤ 1 + w/2 := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log (3/2)))
    (show 0 ≤ 1-w by linarith) lo (show 1-w+w=1 by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero, mul_one,
    Real.exp_log (by norm_num : (0 : ℝ) < 3/2)] at h
  calc
    _ = Real.exp (w*Real.log (3/2)) := by rw [mul_comm]
    _ ≤ _ := h.trans_eq (by ring)

/-- The exponential local factor costs at most 1+w/(p−1). -/
theorem priced_layer_series_le (p J : ℕ) (pp : p.Prime) (w : ℝ) (lo : 0 ≤ w) (hi : w ≤ 1) :
    (∑ j ∈ range (J+1), exponentialLayer (Real.exp (Real.log (3/2)*w)) j/(p : ℝ)^j)
      ≤ 1+w/((p : ℝ)-1) := by
  let x := Real.exp (Real.log (3/2)*w)
  let r := x/(p : ℝ)
  have xp : 1 ≤ x := by
    apply Real.one_le_exp_iff.mpr
    exact mul_nonneg (Real.log_nonneg (by norm_num)) lo
  have sec := exp_price_secant w lo hi
  change x ≤ 1+w/2 at sec
  have p2 : (2 : ℝ) ≤ p := by exact_mod_cast pp.two_le
  have p0 : (0 : ℝ) < p := by linarith
  have x0 : 0 ≤ x := by linarith
  have rt : r < 1 := (div_lt_one p0).mpr (by linarith)
  have r0 : 0 ≤ r := div_nonneg x0 p0.le
  have fact : 0 ≤ (x-1)/(p : ℝ) := div_nonneg (sub_nonneg.mpr xp) p0.le
  have localSum : (∑ j ∈ range (J+1), exponentialLayer x j/(p : ℝ)^j) =
      1 + ((x-1)/(p : ℝ)) * ∑ i ∈ range J, r^i := by
    rw [sum_range_succ', mul_sum]
    simp only [exponentialLayer,pow_zero,div_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    simp only [exponentialLayer,pow_succ,div_pow,r]
    ring
  have geom : (∑ i ∈ range J, r^i) ≤ 1/(1-r) := by
    have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := J) r0 rt
    simpa using h
  change (∑ j ∈ range (J+1), exponentialLayer x j/(p : ℝ)^j) ≤ _
  rw [localSum]
  calc
    _ ≤ 1 + ((x-1)/(p : ℝ))*(1/(1-r)) :=
      add_le_add_left (mul_le_mul_of_nonneg_left geom fact) _
    _ = 1+(x-1)/((p : ℝ)-x) := by
      have rne := (sub_pos.mpr rt).ne'
      dsimp [r] at rne ⊢
      have px : (p : ℝ)-x ≠ 0 := by linarith [show x < (p : ℝ) from (div_lt_one p0).mp rt]
      field_simp [p0.ne',rne,px]
    _ ≤ _ := by
      have d : ((p : ℝ)-1)/2 ≤ (p : ℝ)-x := by linarith
      have dpos : 0 < ((p : ℝ)-1)/2 := by linarith
      apply add_le_add_left
      calc
        _ ≤ (w/2)/(((p : ℝ)-1)/2) :=
          div_le_div₀ (by positivity) (by linarith) dpos d
        _ = _ := by field_simp [show (p : ℝ)-1 ≠ 0 by linarith]

/-- The canonical-bank exponential moment, uniform in the prices. -/
theorem canonical_load_exponential_moment (M : ℕ) (P : Finset ℕ) (w : ℕ → ℝ)
    (mp : 0 < M) (primes : ∀ p ∈ P, p.Prime)
    (weights : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) :
    let μ := ∑ p ∈ P, w p/((p : ℝ)-1)
    let X := load P (fun b p => (b.factorization p : ℝ)) w
    (∑ b ∈ window 0 M, Real.exp (Real.log (3/2)*X b))/M ≤ Real.exp μ := by
  dsimp only
  let V := window 0 M
  let J := fun p : ℕ => V.sup (fun b => b.factorization p)
  let x := fun p => Real.exp (Real.log (3/2)*w p)
  have x1 p (hp : p ∈ P) : 1 ≤ x p :=
    Real.one_le_exp_iff.mpr (mul_nonneg (Real.log_nonneg (by norm_num)) (weights p hp).1)
  have lifted : (∑ b ∈ V, Real.exp (Real.log (3/2)*
        load P (fun b p => (b.factorization p : ℝ)) w b)) =
      ∑ b ∈ V, ∏ p ∈ P, ∑ j ∈ range (J p+1), if p^j ∣ b then exponentialLayer (x p) j else 0 := by
    apply sum_congr rfl
    intro b hb
    simp only [load, mul_sum, Real.exp_sum]
    apply prod_congr rfl
    intro p hp
    rw [exponential_layers b p (J p) (mem_Ioc.mp hb).1.ne' (primes p hp)
      (le_sup (f := fun b : ℕ => b.factorization p) hb)]
    dsimp [x]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [lifted]
  refine (canonical_divisor_layer_product M P J (fun p => exponentialLayer (x p)) mp primes
    (fun p hp j _ => exponentialLayer_nonneg (x1 p hp) j)).trans ?_
  rw [Real.exp_sum]
  apply prod_le_prod
  · intro p hp
    exact sum_nonneg fun j _ => div_nonneg (exponentialLayer_nonneg (x1 p hp) j) (by positivity)
  · intro p hp
    exact (priced_layer_series_le p (J p) (primes p hp) (w p) (weights p hp).1
      (weights p hp).2).trans (by simpa [add_comm] using Real.add_one_le_exp (w p/((p : ℝ)-1)))

end Erdos708
