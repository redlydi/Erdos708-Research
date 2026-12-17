import Erdos708.JointABTPlanarIntensity
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

namespace Erdos708
open MeasureTheory Set Real ProbabilityTheory
open scoped ENNReal
noncomputable section

private def abtRatePDF (w y : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (w*exp (-(w*y)))

private theorem abt_rate_pdf_measurable :
    Measurable (fun p : ℝ×ℝ => abtRatePDF p.1 p.2) :=
  ENNReal.measurable_ofReal.comp (by fun_prop)

/-- Given rate w>0, the planar mark is exponential of rate w.
The zero branch is outside the support of the planar rate intensity. -/
def jointABTRateMarkMeasure (w : ℝ) : Measure ℝ :=
  if 0<w then ((volume : Measure ℝ).restrict (Ioi 0)).withDensity (abtRatePDF w)
  else Measure.dirac 0

def jointABTRateMarkKernel : Kernel ℝ ℝ := by
  refine ⟨jointABTRateMarkMeasure,Measure.measurable_of_measurable_coe _ (fun S hS => ?_)⟩
  have sm : Measurable fun w => ∫⁻ y in S, abtRatePDF w y ∂volume.restrict (Ioi 0) :=
    abt_rate_pdf_measurable.lintegral_prod_right'
  have e : (fun w => jointABTRateMarkMeasure w S) =
      fun w => if 0<w then (∫⁻ y in S,abtRatePDF w y ∂volume.restrict (Ioi 0))
        else Measure.dirac 0 S := by
    funext w
    by_cases hw : 0<w
    · simp [jointABTRateMarkMeasure,hw,withDensity_apply _ hS]
    · simp [jointABTRateMarkMeasure,hw]
  rw [e]
  exact sm.ite measurableSet_Ioi measurable_const

instance joint_abt_rate_markov : IsMarkovKernel jointABTRateMarkKernel := by
  constructor
  intro w
  change IsProbabilityMeasure (jointABTRateMarkMeasure w)
  by_cases hw : 0<w
  · rw [jointABTRateMarkMeasure,if_pos hw]
    constructor
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    let ν := (volume : Measure ℝ).restrict (Ioi 0)
    have i := integrableOn_exp_mul_Ioi (a:=-w) (neg_lt_zero.mpr hw) 0
    have h (y : ℝ) : -(w*y)=(-w)*y := by ring
    simp only [abtRatePDF,h]
    have hi : Integrable (fun y : ℝ => w*exp ((-w)*y)) ν := i.const_mul w
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun y => mul_nonneg hw.le (exp_pos _).le))]
    rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hw)]
    simp [hw.ne']
  · rw [jointABTRateMarkMeasure,if_neg hw]
    infer_instance

/-- The theta=1 plane is the disintegration of its scale rate
intensity by the normalized exponential mark kernel. -/
theorem joint_abt_planar_factorization :
    jointABTPlanarTail 0=(jointABTProjectedTail 0).compProd jointABTRateMarkKernel := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have fM : Measurable (fun w : ℝ => ENNReal.ofReal (exp (-(0*w))/w)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  haveI : SFinite (jointABTProjectedTail 0) := by
    unfold jointABTProjectedTail
    infer_instance
  ext S hS
  rw [Measure.compProd_apply hS]
  unfold jointABTPlanarTail jointABTProjectedTail
  have m : Measurable (fun w : ℝ => jointABTRateMarkKernel w (Prod.mk w ⁻¹' S)) :=
    jointABTRateMarkKernel.measurable_kernel_prodMk_left hS
  rw [withDensity_apply _ hS,lintegral_withDensity_eq_lintegral_mul μ fM m]
  let f : ℝ×ℝ → ℝ≥0∞ := S.indicator (fun p => ENNReal.ofReal (exp (-(p.1*p.2))))
  rw [← lintegral_indicator hS]
  change (∫⁻ p, f p ∂ μ.prod μ)=_
  have fm : Measurable f := (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator hS
  rw [lintegral_prod f fm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with w hw
  change 0<w at hw
  change (∫⁻ y, f (w,y) ∂μ)=
    ENNReal.ofReal (exp (-(0*w))/w)*jointABTRateMarkMeasure w (Prod.mk w ⁻¹' S)
  rw [jointABTRateMarkMeasure,if_pos hw,withDensity_apply _ (measurable_prodMk_left hS),
    ← lintegral_indicator (measurable_prodMk_left hS)]
  change (∫⁻ y, f (w,y) ∂μ)=ENNReal.ofReal (exp (-(0*w))/w)*
    ∫⁻ y, (Prod.mk w ⁻¹' S).indicator (abtRatePDF w) y ∂μ
  have hm : Measurable (abtRatePDF w) := abt_rate_pdf_measurable.comp measurable_prodMk_left
  rw [← lintegral_const_mul _ (hm.indicator (measurable_prodMk_left hS))]
  apply lintegral_congr
  intro y
  by_cases hy : (w,y)∈S
  · have hy' : y ∈ Prod.mk w ⁻¹' S := hy
    simp only [f,indicator_of_mem hy,indicator_of_mem hy',abtRatePDF,zero_mul,neg_zero,exp_zero]
    rw [← ENNReal.ofReal_mul (div_nonneg zero_le_one hw.le)]
    congr 1
    field_simp [hw.ne']
  · have hy' : y ∉ Prod.mk w ⁻¹' S := hy
    simp [f,hy,hy']

end
end Erdos708
