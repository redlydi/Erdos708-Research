import Erdos708.JointABTGlobalLaplace
import Erdos708.JointABTExponentialTailLaw
import Erdos708.JointABTPlanarTailGeometry

namespace Erdos708
open MeasureTheory Set Real Finset
open scoped ENNReal
noncomputable section

/-- Scalar scaling of the actual countable tail sum. -/
theorem joint_abt_global_load_scale (s : ℝ) (w : ℝ×ℝ→ℝ) (q : JointABTPlanarConfiguration) :
    jointABTGlobalLoad (fun z => s*w z) q=s*jointABTGlobalLoad w q := by
  simp only [jointABTGlobalLoad,jointABTChartLoad,← Finset.mul_sum,tsum_mul_left]

/-- The nonnegative rate-tail kernel exponent is exactly the exponent
of the full planar Laplace functional at the rate-tail weight. -/
theorem joint_abt_actual_tail_deficit_exponent (c s : ℝ) (cp : 0<c) (sn : 0≤s) :
    (∫ z, (1-exp (-(s*jointABTRateTailWeight c z))) ∂jointABTPlanarTail 0) =
      (∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal ((1-exp (-(s*y)))*exp (-(c*y))/y)).toReal := by
  let D := fun z : ℝ×ℝ => 1-exp (-(s*jointABTRateTailWeight c z))
  have Dm : Measurable D := measurable_const.sub (continuous_exp.measurable.comp
    ((measurable_const.mul (joint_abt_rate_tail_weight_measurable c)).neg))
  have D0 (z : ℝ×ℝ) : 0≤D z :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg sn (joint_abt_rate_tail_weight_nonnegative c z))))
  have Di : Integrable D (jointABTPlanarTail 0) := by
    refine ((joint_abt_rate_tail_weight_integrable c cp).const_mul s).mono'
      Dm.aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (D0 z)]
    have hb := add_one_le_exp (-(s*jointABTRateTailWeight c z))
    change 1-exp (-(s*jointABTRateTailWeight c z))≤s*jointABTRateTailWeight c z
    linarith only [hb]
  have E (z : ℝ×ℝ) : ENNReal.ofReal (D z)=
      (Prod.fst ⁻¹' Ioi c).indicator (fun z => ENNReal.ofReal (1-exp (-(s*max z.2 0)))) z := by
    classical
    by_cases h : c<z.1
    · have h' : z∈Prod.fst ⁻¹' Ioi c := h
      simp [D,jointABTRateTailWeight,h,h']
    · have h' : z∉Prod.fst ⁻¹' Ioi c := h
      simp [D,jointABTRateTailWeight,h,h']
  have pp :
    (∫⁻ z, ENNReal.ofReal (D z) ∂jointABTPlanarTail 0)=
      ∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal ((1-exp (-(s*y)))*exp (-(c*y))/y) := by
    simp_rw [E]
    rw [lintegral_indicator (measurable_fst measurableSet_Ioi),joint_abt_planar_tail_restrict c cp.le]
    let F (y : ℝ) := ENNReal.ofReal (1-exp (-(s*max y 0)))
    have fm : Measurable F := ENNReal.measurable_ofReal.comp (by fun_prop)
    change (∫⁻ z, F z.2 ∂jointABTPlanarTail c)=_
    rw [← lintegral_map fm measurable_snd,joint_abt_planar_tail_snd]
    unfold jointABTProjectedTail
    have dM : Measurable (fun y : ℝ => ENNReal.ofReal (exp (-(c*y))/y)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [lintegral_withDensity_eq_lintegral_mul _ dM fm]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with y yp
    have y0 : 0<y := yp
    change ENNReal.ofReal (exp (-(c*y))/y)*F y=_
    unfold F
    rw [max_eq_left y0.le,← ENNReal.ofReal_mul (div_nonneg (exp_pos _).le y0.le)]
    congr 1
    ring
  change (∫ z, D z ∂jointABTPlanarTail 0)=_
  rw [← pp,← ofReal_integral_eq_lintegral_ofReal Di (ae_of_all _ D0),
    ENNReal.toReal_ofReal (integral_nonneg D0)]

/-- The actual above-rate total y-mark in the parameter-one planar
Poisson chart model has the exponential law of rate c. -/
theorem joint_abt_actual_rate_tail_law (c : ℝ) (cp : 0<c) :
    jointABTPlanarLaw.map (jointABTGlobalLoad (jointABTRateTailWeight c)) =
      jointABTRateMarkMeasure c := by
  let W := jointABTRateTailWeight c
  have Wm := joint_abt_rate_tail_weight_measurable c
  have Wn := joint_abt_rate_tail_weight_nonnegative c
  have Wi := joint_abt_rate_tail_weight_integrable c cp
  have g : Measurable (jointABTGlobalLoad W) :=
    joint_abt_global_load_measurable W Wm Wn
  haveI : IsProbabilityMeasure (jointABTPlanarLaw.map (jointABTGlobalLoad W)) :=
    isProbabilityMeasure_map g.aemeasurable
  apply joint_abt_tail_law_of_laplace_functional c cp
  · rw [ae_map_iff g.aemeasurable measurableSet_Ici]
    exact .of_forall (fun q => tsum_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => Wn _)))
  · intro s sn
    have expM : Continuous (fun x : ℝ => exp (-(s*x))) := by fun_prop
    rw [integral_map g.aemeasurable expM.aestronglyMeasurable]
    have E (q : JointABTPlanarConfiguration) : -(s*jointABTGlobalLoad W q)=
        -jointABTGlobalLoad (fun z => s*W z) q := by rw [joint_abt_global_load_scale]
    simp_rw [E]
    rw [joint_abt_global_laplace (fun z => s*W z)
        (measurable_const.mul Wm) (fun z => mul_nonneg sn (Wn z)) (Wi.const_mul s),
      joint_abt_actual_tail_deficit_exponent c s cp sn]

end
end Erdos708
