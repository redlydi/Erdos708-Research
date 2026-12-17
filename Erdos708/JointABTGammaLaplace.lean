import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.Prod

namespace Erdos708
open MeasureTheory Set Real
noncomputable section

/-- Finite rate strip in the planar intensity exp(-wy) dw dy. -/
theorem joint_abt_rate_strip_integral (c d y : ℝ) (cd : c≤d) (yp : 0<y) :
    (∫ w in Ioc c d, exp (-(w*y)))=(exp (-(c*y))-exp (-(d*y)))/y := by
  let F : ℝ → ℝ := fun w => -exp (-(w*y))/y
  have der (w : ℝ) : HasDerivAt F (exp (-(w*y))) w := by
    have H := (((hasDerivAt_id w).mul_const y).neg.exp.neg).div_const y
    change HasDerivAt F (- (exp (-(w*y)) * -(1*y)) / y) w at H
    simpa only [one_mul, mul_neg,neg_neg,mul_div_cancel_right₀ _ yp.ne'] using H
  have int : IntervalIntegrable (fun w : ℝ => exp (-(w*y))) volume c d := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [← intervalIntegral.integral_of_le cd,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => der w) int]
  unfold F
  ring

/-- Frullani's finite Laplace exponent for the upper-rate planar
projection, written as a nonnegative identity for Tonelli. -/
theorem joint_abt_gamma_rate_laplace_exponent (c d : ℝ) (cp : 0<c) (cd : c≤d) :
    (∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal ((exp (-(c*y))-exp (-(d*y)))/y)) =
      ENNReal.ofReal (log (d/c)) := by
  let mc := (volume : Measure ℝ).restrict (Ioc c d)
  let my := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  have lhs (y : ℝ) (yp : 0<y) :
      (∫⁻ w, ENNReal.ofReal (exp (-(w*y))) ∂mc) =
        ENNReal.ofReal ((exp (-(c*y))-exp (-(d*y)))/y) := by
    have ii : IntervalIntegrable (fun w : ℝ => exp (-(w*y))) volume c d := by
      apply Continuous.intervalIntegrable
      fun_prop
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le cd] at ii
    rw [← ofReal_integral_eq_lintegral_ofReal ii (ae_of_all _ (fun _ => (exp_pos _).le))]
    rw [joint_abt_rate_strip_integral c d y cd yp]
  have rhs (w : ℝ) (wp : 0<w) :
      (∫⁻ y, ENNReal.ofReal (exp (-(w*y))) ∂my)=ENNReal.ofReal (1/w) := by
    have i := integrableOn_exp_mul_Ioi (a:=-w) (neg_lt_zero.mpr wp) 0
    have ee (y : ℝ) : -(w*y)=(-w)*y := by ring
    simp_rw [ee]
    rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ (fun _ => (exp_pos _).le))]
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr wp)]
    simp
  have swap : (∫⁻ y, ∫⁻ w, ENNReal.ofReal (exp (-(w*y))) ∂mc ∂my) =
      ∫⁻ w, ∫⁻ y, ENNReal.ofReal (exp (-(w*y))) ∂my ∂mc := by
    apply lintegral_lintegral_swap
    change AEMeasurable (fun z : ℝ×ℝ => ENNReal.ofReal (exp (-(z.2*z.1)))) _
    exact (ENNReal.measurable_ofReal.comp (by fun_prop : Measurable (fun z : ℝ×ℝ => exp (-(z.2*z.1))))).aemeasurable
  calc
    _ = ∫⁻ y, ∫⁻ w, ENNReal.ofReal (exp (-(w*y))) ∂mc ∂my := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with y yp
      exact (lhs y yp).symm
    _ = ∫⁻ w, ∫⁻ y, ENNReal.ofReal (exp (-(w*y))) ∂my ∂mc := swap
    _ = ∫⁻ w, ENNReal.ofReal (1/w) ∂mc := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc c d) measurableSet_Ioc] with w hw
      exact rhs w (cp.trans hw.1)
    _ = _ := by
      have nzero : (0:ℝ)∉uIcc c d := by rw [uIcc_of_le cd]; exact fun h => (not_le_of_gt cp) h.1
      have cont : ContinuousOn (fun w : ℝ => 1/w) (uIcc c d) :=
        continuousOn_const.div continuousOn_id (fun w hw => by
          rw [uIcc_of_le cd] at hw
          exact (cp.trans_le hw.1).ne')
      have ii := cont.intervalIntegrable (μ:=volume)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le cd] at ii
      have nn : 0≤ᵐ[mc] (fun w : ℝ => 1/w) := by
        filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioc c d) measurableSet_Ioc] with w hw
        exact div_nonneg zero_le_one (cp.trans hw.1).le
      rw [← ofReal_integral_eq_lintegral_ofReal ii nn,← intervalIntegral.integral_of_le cd]
      rw [integral_one_div nzero]


/-- This is the Laplace exponent of the rate-tail sum in the
theta=1 planar construction. No identification of its point-process
distribution is assumed or made by this analytic calculation. -/
theorem joint_abt_gamma_tail_exponent (c s : ℝ) (cp : 0<c) (sn : 0≤s) :
    (∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal ((1-exp (-(s*y)))*exp (-(c*y))/y)) =
      ENNReal.ofReal (log ((c+s)/c)) := by
  convert joint_abt_gamma_rate_laplace_exponent c (c+s) cp (le_add_of_nonneg_right sn) using 1
  apply lintegral_congr
  intro y
  have E : exp (-((c+s)*y))=exp (-(s*y))*exp (-(c*y)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [E,sub_mul,one_mul]

end
end Erdos708
