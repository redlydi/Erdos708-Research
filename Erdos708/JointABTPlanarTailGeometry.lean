import Erdos708.JointABTPlanarIntensity

namespace Erdos708
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section

/-- Restricting the full planar intensity to rates above c gives the
same tail measure used in the gamma-sum calculation. -/
theorem joint_abt_planar_tail_restrict (c : ℝ) (cn : 0≤c) :
    (jointABTPlanarTail 0).restrict (Prod.fst ⁻¹' Ioi c)=jointABTPlanarTail c := by
  let R : Set (ℝ×ℝ) := Prod.fst ⁻¹' Ioi c
  have hm : MeasurableSet R := measurable_fst measurableSet_Ioi
  have RE : R=(Ioi c) ×ˢ (univ : Set ℝ) := by ext x; simp [R]
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have e : (μ.prod μ).restrict R=((volume : Measure ℝ).restrict (Ioi c)).prod μ := by
    rw [RE,← Measure.restrict_prod_eq_prod_univ]
    rw [show μ.restrict (Ioi c)=volume.restrict (Ioi c) from
      Measure.restrict_restrict_of_subset (fun w hw=>cn.trans_lt hw)]
  ext S hS
  rw [Measure.restrict_apply hS]
  unfold jointABTPlanarTail
  rw [withDensity_apply _ (hS.inter hm),withDensity_apply _ hS]
  change (∫⁻ p in S∩R, ENNReal.ofReal (exp (-(p.1*p.2))) ∂μ.prod μ)=_
  rw [← Measure.restrict_restrict hS,e]

/-- At parameter one, the intensity-weighted total tail mark has
the finite first moment 1/c. -/
theorem joint_abt_planar_tail_first_moment (c : ℝ) (cp : 0<c) :
    (∫⁻ z : ℝ×ℝ, ENNReal.ofReal z.2 ∂jointABTPlanarTail c)=
      ENNReal.ofReal (1/c) := by
  rw [← lintegral_map ENNReal.measurable_ofReal measurable_snd,joint_abt_planar_tail_snd]
  unfold jointABTProjectedTail
  have fm : Measurable (fun x : ℝ => ENNReal.ofReal (exp (-(c*x))/x)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [lintegral_withDensity_eq_lintegral_mul _ fm ENNReal.measurable_ofReal]
  have v : (∫⁻ x in Ioi 0, (ENNReal.ofReal (exp (-(c*x))/x))*ENNReal.ofReal x) =
      ∫⁻ x in Ioi 0, ENNReal.ofReal (exp ((-c)*x)) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi (0:ℝ)) measurableSet_Ioi] with x hx
    have xp : 0<x := hx
    rw [← ENNReal.ofReal_mul (div_nonneg (exp_pos _).le xp.le),div_mul_cancel₀ _ xp.ne',neg_mul]
  change (∫⁻ x in Ioi 0, ENNReal.ofReal (exp (-(c*x))/x)*ENNReal.ofReal x)=_
  rw [v]
  have i := integrableOn_exp_mul_Ioi (a:=-c) (neg_lt_zero.mpr cp) 0
  rw [← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ (fun _ => (exp_pos _).le)),
    integral_exp_mul_Ioi (neg_lt_zero.mpr cp)]
  simp

/-- The nonnegative integrable mark used to compute the Laplace
functional of the planar tail sum. -/
def jointABTRateTailWeight (c : ℝ) (z : ℝ×ℝ) : ℝ :=
  if c<z.1 then max z.2 0 else 0

theorem joint_abt_rate_tail_weight_measurable (c : ℝ) :
    Measurable (jointABTRateTailWeight c) := by
  unfold jointABTRateTailWeight
  exact ((measurable_snd.max measurable_const).ite
    (measurable_fst measurableSet_Ioi) measurable_const)

theorem joint_abt_rate_tail_weight_nonnegative (c : ℝ) (z : ℝ×ℝ) :
    0≤jointABTRateTailWeight c z := by
  unfold jointABTRateTailWeight
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

theorem joint_abt_rate_tail_weight_integrable (c : ℝ) (cp : 0<c) :
    Integrable (jointABTRateTailWeight c) (jointABTPlanarTail 0) := by
  refine ⟨(joint_abt_rate_tail_weight_measurable c).aestronglyMeasurable,?_⟩
  have eq (z : ℝ×ℝ) : ‖jointABTRateTailWeight c z‖ₑ =
      (Prod.fst ⁻¹' Ioi c).indicator (fun z : ℝ×ℝ => ENNReal.ofReal z.2) z := by
    rw [← ofReal_norm_eq_enorm]
    unfold jointABTRateTailWeight
    by_cases hz : c<z.1
    · have h : z ∈ Prod.fst ⁻¹' Ioi c := hz
      rw [if_pos hz,Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _),indicator_of_mem h]
      by_cases yn : 0≤z.2
      · rw [max_eq_left yn]
      · rw [max_eq_right (not_le.mp yn).le,ENNReal.ofReal_zero,
          ENNReal.ofReal_eq_zero.mpr (not_le.mp yn).le]
    · have h : z ∉ Prod.fst ⁻¹' Ioi c := hz
      simp [hz,h]
  change (∫⁻ z, ‖jointABTRateTailWeight c z‖ₑ ∂jointABTPlanarTail 0)<⊤
  simp_rw [eq]
  rw [lintegral_indicator (measurable_fst measurableSet_Ioi),joint_abt_planar_tail_restrict c cp.le,
    joint_abt_planar_tail_first_moment c cp]
  exact ENNReal.ofReal_lt_top

end
end Erdos708
