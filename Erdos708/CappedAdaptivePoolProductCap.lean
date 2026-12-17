import Erdos708.CappedActualAdaptive

namespace Erdos708
open Finset Filter Real

theorem capped_prime_pool_product_exponent (M : ℕ) (κ : ℝ)
    (m1 : 1 ≤ M) (κ0 : 0 < κ) (κ1 : κ ≤ 1/5) :
    let k := ⌈2/κ⌉₊
    (((M:ℝ)^(κ/4))^(k+1)) ≤ (M:ℝ)^(3/5:ℝ) := by
  intro k
  have n0 : 0 ≤ 2/κ := by positivity
  have ub := (Nat.ceil_lt_add_one n0).le
  change (k:ℝ) ≤ 2/κ+1 at ub
  have eub : κ/4*((k:ℝ)+1) ≤ 3/5 := by
    have mul := mul_le_mul_of_nonneg_left (add_le_add_right ub 1)
      (show 0 ≤ κ/4 by positivity)
    have eq : κ/4*(2/κ+1+1) = 1/2+κ/2 := by field_simp [κ0.ne']; ring
    rw [eq] at mul
    linarith only [mul,κ1]
  rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg M),Nat.cast_add,Nat.cast_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast m1) eub

theorem capped_eventual_prime_pool_product_exponent :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let k := ⌈2/cappedAdaptiveKappa M A⌉₊
      cappedAdaptivePZero M A^(k+1) ≤ (M:ℝ)^(3/5:ℝ) := by
  have ht : Tendsto (fun M : ℕ => log (log (log (M:ℝ)))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have dt : Tendsto (fun M : ℕ => log (log (M:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [dt.eventually_ge_atTop 1,capped_actual_adaptive_lower_scales 1 le_rfl,
    ht.eventually_ge_atTop 5,eventually_ge_atTop (1:ℕ)] with M d1 scales large m1
  intro A h
  have hh := scales A (by simpa using h)
  let ell := cappedAdaptiveEll M A
  let f := cappedAdaptiveF M A
  have f1 : 1 ≤ f := hh.1
  have d0 : 0 < log (log (M:ℝ)) := zero_lt_one.trans_le d1
  have e5 : 5 ≤ ell := large.trans (Real.log_le_log d0 (le_max_right _ _))
  have ep : 0 < ell := by linarith
  have fp : 0 < f := by linarith
  have prod : 5 ≤ ell*f := by nlinarith only [mul_le_mul e5 f1 (by norm_num : (0:ℝ)≤1) ep.le]
  have kp : 0 < cappedAdaptiveKappa M A := one_div_pos.mpr (mul_pos ep fp)
  have kule : cappedAdaptiveKappa M A ≤ 1/5 :=
    one_div_le_one_div_of_le (by norm_num) prod
  exact capped_prime_pool_product_exponent M _ m1 kp kule

end Erdos708
