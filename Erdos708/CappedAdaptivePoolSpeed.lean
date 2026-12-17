import Erdos708.CappedActualAdaptive

namespace Erdos708
open Finset Filter Real

theorem capped_prime_pool_finite_speed (ell f t R : ℝ)
    (e1 : 1 ≤ ell) (r1 : 1 ≤ R) (rf : R ≤ f) (fe : f ≤ ell)
    (budget : ell^2*f^2 ≤ t) :
    let k := ⌈2/(1/(ell*f))⌉₊
    0 < k ∧ (k:ℝ) ≤ 3*ell^2 ∧
      R*((k:ℝ)*ell) ≤ 3*t ∧ R*((k:ℝ)*log k) ≤ 15*t := by
  intro k
  have ep : 0 < ell := by linarith
  have fp : 0 < f := by linarith
  have rp : 0 < R := by linarith
  have ef1 : 1 ≤ ell*f := one_le_mul_of_one_le_of_one_le e1 (r1.trans rf)
  have ex : 2/(1/(ell*f)) = 2*(ell*f) := by rw [div_div_eq_mul_div,div_one]
  have kpos : (0:ℝ) < k := by
    exact (by positivity : 0 < 2*(ell*f)).trans_le
      (ex ▸ Nat.le_ceil (2/(1/(ell*f))))
  have kah : (k:ℝ) ≤ 3*(ell*f) := by
    have H := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2/(1/(ell*f)))).le
    change (k:ℝ) ≤ 2/(1/(ell*f))+1 at H
    rw [ex] at H
    linarith only [H,ef1]
  have ksq : (k:ℝ) ≤ 3*ell^2 := by
    calc
      _ ≤ 3*(ell*f) := kah
      _ ≤ 3*ell^2 := by
        have h := mul_le_mul_of_nonneg_left fe ep.le
        nlinarith only [h]
  have rel : R*((k:ℝ)*ell) ≤ 3*t := by
    calc
      _ ≤ f*((3*(ell*f))*ell) := by gcongr
      _ = 3*(ell^2*f^2) := by ring
      _ ≤ 3*t := by linarith only [budget]
  have lk : log (k:ℝ) ≤ 5*ell := by
    have H := log_le_log kpos ksq
    rw [log_mul (by norm_num : (3:ℝ) ≠ 0) (pow_pos ep _).ne',log_pow] at H
    norm_num at H
    have a := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
    have b := log_le_self ep.le
    linarith only [H,a,b,e1]
  have rel2 : R*((k:ℝ)*log k) ≤ 15*t := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lk kpos.le) rp.le
    linarith only [h,rel]
  exact ⟨Nat.cast_pos.mp kpos,ksq,rel,rel2⟩

theorem capped_eventual_prime_pool_speed (R : ℝ) (r1 : 1 ≤ R) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      R^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let ell := cappedAdaptiveEll M A
      let k := ⌈2/cappedAdaptiveKappa M A⌉₊
      0 < k ∧ (k:ℝ) ≤ 3*ell^2 ∧
        R*((k:ℝ)*ell) ≤ 3*cappedAdaptiveT M A ∧
        R*((k:ℝ)*log k) ≤ 15*cappedAdaptiveT M A := by
  filter_upwards [capped_actual_adaptive_lower_scales R r1] with M scales
  intro A h
  obtain ⟨rf,_,budget⟩ := scales A h
  have fe : cappedAdaptiveF M A ≤ cappedAdaptiveEll M A := min_le_left _ _
  exact capped_prime_pool_finite_speed _ _ _ R (r1.trans (rf.trans fe)) r1 rf fe budget

end Erdos708
