import Erdos708.JointABTPlanarIntensity
import Mathlib.Probability.Distributions.Poisson

namespace Erdos708
open MeasureTheory Set Real ProbabilityTheory
open scoped ENNReal
noncomputable section

/-- The parameter-one scale intensity assigns logarithmic mass
to each bounded interval bounded away from zero. -/
theorem joint_abt_scale_Ioc (a b : ℝ) (ap : 0<a) (ab : a≤b) :
    jointABTProjectedTail 0 (Ioc a b)=ENNReal.ofReal (log (b/a)) := by
  unfold jointABTProjectedTail
  rw [withDensity_apply _ measurableSet_Ioc]
  simp only [zero_mul,neg_zero,exp_zero]
  have sub : Ioc a b⊆Ioi (0:ℝ) := fun x hx => ap.trans hx.1
  rw [Measure.restrict_restrict_of_subset sub]
  have nzero : (0:ℝ)∉uIcc a b := by
    rw [uIcc_of_le ab]
    exact fun h => (not_le_of_gt ap) h.1
  have hc : ContinuousOn (fun x : ℝ => 1/x) (uIcc a b) :=
    continuousOn_const.div continuousOn_id (fun x hx => by
      rw [uIcc_of_le ab] at hx
      exact (ap.trans_le hx.1).ne')
  have ii := hc.intervalIntegrable (μ:=volume)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ab] at ii
  have nn : 0≤ᵐ[volume.restrict (Ioc a b)] (fun x : ℝ => 1/x) := by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc a b) measurableSet_Ioc] with x hx
    exact div_nonneg zero_le_one (ap.trans hx.1).le
  rw [← ofReal_integral_eq_lintegral_ofReal ii nn,← intervalIntegral.integral_of_le ab,
    integral_one_div nzero]

/-- Every dyadic rate chart has the same finite positive intensity. -/
theorem joint_abt_dyadic_rate_chart_mass (k : ℤ) :
    jointABTPlanarTail 0 (Prod.fst ⁻¹' Ioc ((2:ℝ)^k) ((2:ℝ)^(k+1))) =
      ENNReal.ofReal (log 2) := by
  have kp : 0<(2:ℝ)^k := zpow_pos (by norm_num) _
  have kp' : (2:ℝ)^k≤(2:ℝ)^(k+1) := by
    rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one]
    linarith only [kp]
  rw [← Measure.map_apply measurable_fst measurableSet_Ioc,joint_abt_planar_full_fst,
    joint_abt_scale_Ioc _ _ kp kp']
  rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one]
  rw [mul_comm, mul_div_cancel_right₀ _ kp.ne']

/-- The zero-count Poisson factor for an intervening rate strip in
the consecutive-density computation. -/
theorem joint_abt_rate_strip_void_probability (a b : ℝ) (ap : 0<a) (ab : a≤b) :
    poissonPMFReal (Real.toNNReal (log (b/a))) 0 = a/b := by
  have bp : 0<b := ap.trans_le ab
  have ratio : 1≤b/a := (le_div_iff₀ ap).mpr (by simpa using ab)
  unfold poissonPMFReal
  rw [Real.coe_toNNReal _ (log_nonneg ratio)]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,mul_one,div_one,exp_neg]
  rw [exp_log (div_pos bp ap),inv_div]

end
end Erdos708
