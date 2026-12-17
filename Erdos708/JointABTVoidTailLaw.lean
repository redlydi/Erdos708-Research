import Erdos708.JointABTVoidTail

namespace Erdos708
open MeasureTheory Set Real Finset
open scoped ENNReal
noncomputable section

def jointABTRateWindowVoid (b d : ℝ) : Set JointABTPlanarConfiguration :=
  {q | jointABTGlobalLoad (jointABTRateWindowCountWeight b d) q=0}

theorem joint_abt_rate_window_void_measurable (b d : ℝ) :
    MeasurableSet (jointABTRateWindowVoid b d) := by
  apply measurableSet_eq_fun
  · exact joint_abt_global_load_measurable _ (joint_abt_rate_window_weight_measurable b d)
      (fun z => by unfold jointABTRateWindowCountWeight; split_ifs <;> norm_num)
  · exact measurable_const

theorem joint_abt_rate_window_void_mass (b d : ℝ) (bp : 0<b) (bd : b≤d) :
    jointABTPlanarLaw (jointABTRateWindowVoid b d)=ENNReal.ofReal (b/d) := by
  classical
  let S := jointABTRateWindowVoid b d
  have sm := joint_abt_rate_window_void_measurable b d
  have e := joint_abt_void_tail_laplace b d bp bd (fun _ => 0) measurable_const
    (fun _ => le_rfl) (integrable_zero _ _ _) (fun _ _ => rfl)
  have z (q : JointABTPlanarConfiguration) : jointABTGlobalLoad (fun _ => 0) q=0 := by
    simp [jointABTGlobalLoad,jointABTChartLoad]
  simp only [z,neg_zero,exp_zero,one_mul,sub_self,integral_zero] at e
  have j : (∫ q, (if jointABTGlobalLoad (jointABTRateWindowCountWeight b d) q=0 then (1:ℝ) else 0)
      ∂jointABTPlanarLaw)=(jointABTPlanarLaw S).toReal := by
    have I (q : JointABTPlanarConfiguration) :
        (if jointABTGlobalLoad (jointABTRateWindowCountWeight b d) q=0 then (1:ℝ) else 0)=
          S.indicator (fun _=>1) q := by
      by_cases h : q∈S
      · have d : jointABTGlobalLoad (jointABTRateWindowCountWeight b d) q=0 := h
        simp [h,d]
      · have d : jointABTGlobalLoad (jointABTRateWindowCountWeight b d) q≠0 := h
        simp [h,d]
    simp_rw [I]
    rw [integral_indicator sm,integral_const,Measure.real_def,Measure.restrict_apply_univ]
    simp [S]
  rw [← ENNReal.ofReal_toReal (measure_ne_top _ _),← j,e]

/-- The actual above-rate total, jointly with the void event in a
disjoint finite lower rate strip. This is the gamma-density/void
factorization needed in the ABT consecutive-tuple calculation. -/
theorem joint_abt_rate_tail_void_factored_law (b d a : ℝ)
    (bp : 0<b) (bd : b≤d) (da : d≤a) :
    ((jointABTPlanarLaw.restrict (jointABTRateWindowVoid b d)).map
      (jointABTGlobalLoad (jointABTRateTailWeight a))) =
      ENNReal.ofReal (b/d) • jointABTRateMarkMeasure a := by
  classical
  have dp : 0<d := bp.trans_le bd
  have ap : 0<a := dp.trans_le da
  let S := jointABTRateWindowVoid b d
  have sm := joint_abt_rate_window_void_measurable b d
  let W := jointABTRateTailWeight a
  let f := jointABTGlobalLoad W
  have fm : Measurable f := joint_abt_global_load_measurable W
    (joint_abt_rate_tail_weight_measurable a) (joint_abt_rate_tail_weight_nonnegative a)
  let m := (jointABTPlanarLaw.restrict S).map f
  let r := ENNReal.ofReal (b/d)
  have rp : 0<r := ENNReal.ofReal_pos.mpr (div_pos bp dp)
  have rt : r≠⊤ := ENNReal.ofReal_ne_top
  have mu : m univ=r := by
    unfold m
    rw [Measure.map_apply fm MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    exact joint_abt_rate_window_void_mass b d bp bd
  let p := r⁻¹ • m
  haveI : IsProbabilityMeasure p := by
    constructor
    unfold p
    rw [Measure.smul_apply,smul_eq_mul,mu,ENNReal.inv_mul_cancel rp.ne' rt]
  haveI : IsProbabilityMeasure (jointABTRateMarkMeasure a) := by
    change IsProbabilityMeasure (jointABTRateMarkKernel a)
    infer_instance
  have Ppos : ∀ᵐ x ∂p, 0≤x := by
    rw [ae_iff]
    change (r⁻¹ • m) {x | ¬0≤x}=0
    rw [Measure.smul_apply,smul_eq_mul]
    have z : m {x | ¬0≤x}=0 := by
      unfold m
      have ms : MeasurableSet {x : ℝ | ¬0≤x} := measurableSet_Ici.compl
      rw [Measure.map_apply fm ms]
      have empty : f ⁻¹' {x | ¬0≤x}=∅ := by
        ext q
        constructor
        · intro hq
          exact (hq (tsum_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => joint_abt_rate_tail_weight_nonnegative a _)))).elim
        · simp
      rw [empty,measure_empty]
    rw [z,mul_zero]
  have E (s : ℝ) (sn : 0≤s) :
      (∫ y, exp (-(s*y)) ∂m)=
        (∫ y, exp (-(s*y)) ∂jointABTRateMarkMeasure a)*(b/d) := by
    let V := fun z => s*W z
    have vM : Measurable V := measurable_const.mul (joint_abt_rate_tail_weight_measurable a)
    have vp (z : ℝ×ℝ) : 0≤V z := mul_nonneg sn (joint_abt_rate_tail_weight_nonnegative a z)
    have vi : Integrable V (jointABTPlanarTail 0) :=
      (joint_abt_rate_tail_weight_integrable a ap).const_mul s
    have sep (z : ℝ×ℝ) (hz : z.1∈Ioc b d) : V z=0 := by
      simp [V,W,jointABTRateTailWeight,not_lt_of_ge (hz.2.trans da)]
    have expM : Continuous (fun x : ℝ => exp (-(s*x))) := by fun_prop
    have main := joint_abt_void_tail_laplace b d bp bd V vM vp vi sep
    have h (q : JointABTPlanarConfiguration) : jointABTGlobalLoad V q=s*f q :=
      joint_abt_global_load_scale s W q
    simp_rw [h] at main
    have mark := joint_abt_actual_rate_tail_law a ap
    have Wreal : (∫ y,exp (-(s*y)) ∂jointABTRateMarkMeasure a)=
        (∫ q,exp (-(s*f q)) ∂jointABTPlanarLaw) := by
      rw [← mark]
      exact integral_map fm.aemeasurable expM.aestronglyMeasurable
    have Wlap := joint_abt_global_laplace V vM vp vi
    simp_rw [h] at Wlap
    rw [Wreal,Wlap]
    unfold m
    rw [integral_map fm.aemeasurable expM.aestronglyMeasurable,← integral_indicator sm]
    convert main using 1
    apply integral_congr_ae
    refine .of_forall fun q => ?_
    by_cases hq : q∈S
    · have hq' := hq
      change jointABTGlobalLoad (jointABTRateWindowCountWeight b d) q=0 at hq'
      simp [show q∈jointABTRateWindowVoid b d from hq,hq']
    · have hq' := hq
      change jointABTGlobalLoad (jointABTRateWindowCountWeight b d) q≠0 at hq'
      simp [show q∉jointABTRateWindowVoid b d from hq,hq']
  have pe : p=jointABTRateMarkMeasure a := by
    apply joint_abt_nonnegative_laplace_determines_law p _ Ppos (joint_abt_rate_mark_nonnegative a ap)
    intro k
    unfold p
    rw [integral_smul_measure]
    simp only [smul_eq_mul,ENNReal.toReal_inv]
    simp_rw [show ∀ x:ℝ, -(k:ℝ)*x=-((k:ℝ)*x) from fun x => by ring]
    rw [E _ (Nat.cast_nonneg _)]
    rw [show r.toReal=b/d from ENNReal.toReal_ofReal (div_nonneg bp.le dp.le)]
    field_simp [bp.ne',dp.ne'] <;> ring
  change m=r • jointABTRateMarkMeasure a
  rw [← pe]
  unfold p
  rw [smul_smul,ENNReal.mul_inv_cancel rp.ne' rt,one_smul]

end
end Erdos708
