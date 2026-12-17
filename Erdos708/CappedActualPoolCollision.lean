import Erdos708.DenseFactorial
import Mathlib.Algebra.Order.Ring.Pow

namespace Erdos708

/-- The deletion reserve k/U costs a relative factor at most 1/k
in the k-fold mass when a≥k³/U. -/
theorem capped_prime_pool_collision_loss (U k : ℕ) (a : ℝ)
    (hu : 0 < U) (hk : 0 < k) (ha : (k:ℝ)^3/U ≤ a) :
    let r := a-(k:ℝ)/U
    0 ≤ r ∧ (1-1/(k:ℝ))*a^k ≤ r^k := by
  intro r
  have up : (0:ℝ) < U := Nat.cast_pos.mpr hu
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have ap : 0 < a := (div_pos (pow_pos kp _) up).trans_le ha
  have cubic : (k:ℝ)^3 ≤ a*U := (div_le_iff₀ up).mp ha
  have sq1 : (1:ℝ) ≤ (k:ℝ)^2 := one_le_pow₀ k1
  have kcube : (k:ℝ) ≤ (k:ℝ)^3 := by
    have := mul_le_mul_of_nonneg_left sq1 kp.le
    nlinarith only [this]
  have rn : 0 ≤ r := sub_nonneg.mpr ((div_le_iff₀ up).mpr (kcube.trans cubic))
  refine ⟨rn,?_⟩
  let x := (k:ℝ)/(U*a)
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  have hx : x ≤ 1 := by
    dsimp [x]
    apply (div_le_iff₀ (mul_pos up ap)).mpr
    simpa [mul_comm] using kcube.trans cubic
  have kx : (k:ℝ)*x ≤ 1/(k:ℝ) := by
    dsimp [x]
    have h : (0:ℝ) < (U:ℝ)*a := mul_pos up ap
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ h kp).mpr
    nlinarith only [cubic]
  have bern := one_add_mul_le_pow (show (-2:ℝ) ≤ -x by linarith only [hx]) k
  have b : 1-1/(k:ℝ) ≤ (1-x)^k := by
    have h : 1-1/(k:ℝ) ≤ 1+(k:ℝ)*(-x) := by linarith only [kx]
    exact h.trans (by simpa only [sub_eq_add_neg] using bern)
  have er : (1-x)*a = r := by
    dsimp [x,r]
    field_simp [up.ne',ap.ne']; ring
  calc
    _ ≤ (1-x)^k*a^k := mul_le_mul_of_nonneg_right b (pow_nonneg ap.le _)
    _ = _ := by rw [← mul_pow,er]

theorem capped_prime_pool_falling_choose (k n : ℕ) :
    falling k (n:ℝ) = (k.factorial:ℝ)*(n.choose k:ℝ) := by
  suffices hh : falling k (n:ℝ) = (n.descFactorial k:ℝ) by
    rw [hh,Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  induction k generalizing n with
  | zero => simp [falling]
  | succ k ih =>
    cases n with
    | zero => simp [falling]
    | succ n =>
      rw [falling,Nat.succ_descFactorial_succ,Nat.cast_mul,Nat.cast_succ,add_sub_cancel_right,ih]

end Erdos708
