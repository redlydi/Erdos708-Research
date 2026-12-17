import Erdos708.JointABTRateKernel
import Erdos708.JointABTGammaLaplace
import Erdos708.JointABTLaplaceUniqueness

namespace Erdos708
open MeasureTheory Set Real ProbabilityTheory
open scoped ENNReal
noncomputable section

theorem joint_abt_rate_mark_nonnegative (c : ℝ) (cp : 0<c) :
    ∀ᵐ y ∂jointABTRateMarkMeasure c, 0≤y := by
  rw [ae_iff]
  rw [show ({y : ℝ | ¬0≤y})=Iio 0 by ext y; exact not_le]
  rw [jointABTRateMarkMeasure,if_pos cp,withDensity_apply _ measurableSet_Iio,
    Measure.restrict_restrict measurableSet_Iio]
  rw [show (Iio (0:ℝ) ∩ Ioi 0)=∅ by
    ext x
    constructor
    · rintro ⟨hx,hy⟩
      exact ((not_lt_of_ge (show x≤0 from hx.le)) (show (0:ℝ)<x from hy)).elim
    · simp,
    Measure.restrict_empty,lintegral_zero_measure]

theorem joint_abt_rate_mark_laplace (c s : ℝ) (cp : 0<c) (sn : 0≤s) :
    (∫ y, exp (-(s*y)) ∂jointABTRateMarkMeasure c)=c/(c+s) := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let f := fun y : ℝ => ENNReal.ofReal (c*exp (-(c*y)))
  let q := fun y : ℝ => exp (-(s*y))
  rw [jointABTRateMarkMeasure,if_pos cp]
  change (∫ y, q y ∂μ.withDensity f)=_
  have fm : Measurable f := ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [integral_withDensity_eq_integral_toReal_smul fm (by exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) q]
  have E (y : ℝ) : (f y).toReal • q y = c*exp (-(c+s)*y) := by
    change (f y).toReal*q y=c*exp (-(c+s)*y)
    rw [show (f y).toReal=c*exp (-(c*y)) from ENNReal.toReal_ofReal (by positivity)]
    rw [mul_assoc,← exp_add]
    change c*exp (-(c*y)+-(s*y))=_
    rw [show -(c*y)+-(s*y)=-(c+s)*y by ring]
  simp_rw [E]
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr (add_pos_of_pos_of_nonneg cp sn))]
  simp only [mul_zero, exp_zero]
  rw [neg_div_neg_eq,mul_one_div]

/-- At parameter one, the rate-tail sum law is exponential once its
Poisson Laplace functional has been established. The analytic tail
exponent and uniqueness of the law are discharged here. -/
theorem joint_abt_tail_law_of_laplace_functional
    (c : ℝ) (cp : 0<c) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (np : ∀ᵐ x ∂ν, 0≤x)
    (functional : ∀ s : ℝ, 0≤s →
      (∫ x, exp (-(s*x)) ∂ν)=
        exp (-((∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal ((1-exp (-(s*y)))*exp (-(c*y))/y)).toReal))) :
    ν=jointABTRateMarkMeasure c := by
  haveI : IsProbabilityMeasure (jointABTRateMarkMeasure c) := by
    change IsProbabilityMeasure (jointABTRateMarkKernel c)
    infer_instance
  apply joint_abt_nonnegative_laplace_determines_law ν _ np (joint_abt_rate_mark_nonnegative c cp)
  intro k
  let s : ℝ := k
  have sn : 0≤s := Nat.cast_nonneg _
  have cs : 0<c+s := add_pos_of_pos_of_nonneg cp sn
  have ge : 1≤(c+s)/c := (le_div_iff₀ cp).mpr (by linarith)
  change (∫ x,exp (-s*x) ∂ν)=∫ x,exp (-s*x) ∂jointABTRateMarkMeasure c
  have ne (x : ℝ) : -s*x=-(s*x) := by ring
  simp_rw [ne]
  rw [functional s sn,joint_abt_gamma_tail_exponent c s cp sn,
    ENNReal.toReal_ofReal (log_nonneg ge),exp_neg,exp_log (div_pos cs cp),
    joint_abt_rate_mark_laplace c s cp sn,inv_div]

end
end Erdos708
