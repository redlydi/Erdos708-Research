import Erdos708.JointABTGlobalLaplace
import Erdos708.JointABTPlanarTailGeometry

namespace Erdos708
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology
noncomputable section

/-- Linearity of the actual global load for integrable nonnegative
weights, with summability justified by the planar Campbell identity. -/
theorem joint_abt_global_load_add_ae (w v : ℝ×ℝ→ℝ)
    (wm : Measurable w) (vm : Measurable v) (wn : ∀ x, 0≤w x) (vn : ∀ x, 0≤v x)
    (wi : Integrable w (jointABTPlanarTail 0)) (vi : Integrable v (jointABTPlanarTail 0)) :
    ∀ᵐ q ∂jointABTPlanarLaw, jointABTGlobalLoad (w+v) q=
      jointABTGlobalLoad w q+jointABTGlobalLoad v q := by
  filter_upwards [joint_abt_global_load_summable_ae w wm wn wi,
    joint_abt_global_load_summable_ae v vm vn vi] with q ws vs
  unfold jointABTGlobalLoad jointABTChartLoad at *
  simp_rw [Pi.add_apply,Finset.sum_add_distrib]
  exact tsum_add ws vs

/-- Independent Laplace factors for disjoint planar supports. -/
theorem joint_abt_disjoint_support_joint_laplace (w v : ℝ×ℝ→ℝ)
    (wm : Measurable w) (vm : Measurable v) (wn : ∀ x, 0≤w x) (vn : ∀ x, 0≤v x)
    (wi : Integrable w (jointABTPlanarTail 0)) (vi : Integrable v (jointABTPlanarTail 0))
    (disj : ∀ x, w x=0 ∨ v x=0) :
    (∫ q, exp (-jointABTGlobalLoad w q)*exp (-jointABTGlobalLoad v q) ∂jointABTPlanarLaw) =
      exp (-(∫ z,1-exp (-w z) ∂jointABTPlanarTail 0))*
      exp (-(∫ z,1-exp (-v z) ∂jointABTPlanarTail 0)) := by
  have E : (fun q => exp (-jointABTGlobalLoad w q)*exp (-jointABTGlobalLoad v q)) =ᵐ[jointABTPlanarLaw]
      (fun q => exp (-jointABTGlobalLoad (w+v) q)) := by
    filter_upwards [joint_abt_global_load_add_ae w v wm vm wn vn wi vi] with q eq
    rw [eq,← exp_add]
    congr 1
    ring
  rw [integral_congr_ae E,joint_abt_global_laplace (w+v) (wm.add vm)
    (fun z => add_nonneg (wn z) (vn z)) (wi.add vi)]
  have deficit_integrable (u : ℝ×ℝ→ℝ) (um : Measurable u) (un : ∀ x,0≤u x)
      (ui : Integrable u (jointABTPlanarTail 0)) :
      Integrable (fun z=>1-exp (-u z)) (jointABTPlanarTail 0) := by
    apply ui.mono' (measurable_const.sub (continuous_exp.measurable.comp um.neg)).aestronglyMeasurable
    filter_upwards with z
    change ‖1-exp (-u z)‖≤u z
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (un z))))]
    linarith only [add_one_le_exp (-u z)]
  have ep (z : ℝ×ℝ) : 1-exp (-(w+v) z) = (1-exp (-w z))+(1-exp (-v z)) := by
    cases disj z with
    | inl he => simp [he]
    | inr he => simp [he]
  simp_rw [ep]
  rw [integral_add (deficit_integrable w wm wn wi) (deficit_integrable v vm vn vi),neg_add,exp_add]

/-- Indicator weight for a finite intervening interval of rates. -/
def jointABTRateWindowCountWeight (b d : ℝ) (z : ℝ×ℝ) : ℝ :=
  if z.1∈Ioc b d then 1 else 0

theorem joint_abt_rate_window_weight_measurable (b d : ℝ) :
    Measurable (jointABTRateWindowCountWeight b d) := by
  unfold jointABTRateWindowCountWeight
  exact measurable_const.ite (measurable_fst measurableSet_Ioc) measurable_const

theorem joint_abt_rate_window_weight_integrable (b d : ℝ) (bp : 0<b) (bd : b≤d) :
    Integrable (jointABTRateWindowCountWeight b d) (jointABTPlanarTail 0) := by
  classical
  let S : Set (ℝ×ℝ) := Prod.fst ⁻¹' Ioc b d
  have sm : MeasurableSet S := measurable_fst measurableSet_Ioc
  have m : jointABTPlanarTail 0 S < ⊤ := by
    unfold S
    rw [← Measure.map_apply measurable_fst measurableSet_Ioc,joint_abt_planar_full_fst,
      joint_abt_scale_Ioc b d bp bd]
    exact ENNReal.ofReal_lt_top
  have i : IntegrableOn (fun _ : ℝ×ℝ => (1:ℝ)) S (jointABTPlanarTail 0) :=
    integrableOn_const.mpr (.inr m)
  have f : jointABTRateWindowCountWeight b d=S.indicator (fun _ => (1:ℝ)) := by
    funext z
    simp [S,jointABTRateWindowCountWeight,Set.indicator_apply]
  rw [f]
  exact (integrable_indicator_iff sm).mpr i

end
end Erdos708
