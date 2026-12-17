import Erdos708.JointABTDisjointLaplace
import Erdos708.JointABTActualTail

namespace Erdos708
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology
noncomputable section

/-- An empty finite rate strip contributes the exact scale-Poisson void
factor, independently of any nonnegative integrable test with disjoint
support. This is the void/tail product in the ABT consecutive law. -/
theorem joint_abt_void_tail_laplace (b d : ℝ) (bp : 0<b) (bd : b≤d)
    (w : ℝ×ℝ→ℝ) (wm : Measurable w) (wn : ∀ x,0≤w x)
    (wi : Integrable w (jointABTPlanarTail 0))
    (sep : ∀ z : ℝ×ℝ, z.1∈Ioc b d → w z=0) :
    (∫ q, exp (-jointABTGlobalLoad w q) *
      (if jointABTGlobalLoad (jointABTRateWindowCountWeight b d) q=0 then 1 else 0)
      ∂jointABTPlanarLaw) =
      exp (-(∫ z,1-exp (-w z) ∂jointABTPlanarTail 0))*(b/d) := by
  classical
  let v := jointABTRateWindowCountWeight b d
  let D := fun z : ℝ×ℝ => 1-exp (-w z)
  let μ := jointABTPlanarTail 0
  let S : Set (ℝ×ℝ) := Prod.fst ⁻¹' Ioc b d
  let F (n : ℕ) (q : JointABTPlanarConfiguration) :=
    exp (-jointABTGlobalLoad w q)*exp (-(n:ℝ)*jointABTGlobalLoad v q)
  have vs (z : ℝ×ℝ) : v z=if z∈S then 1 else 0 := by
    by_cases hz : z∈S
    · have h : z.1∈Ioc b d := hz
      simp [v,jointABTRateWindowCountWeight,hz,h]
    · have h : z.1∉Ioc b d := hz
      simp [v,jointABTRateWindowCountWeight,hz,h]
  have vn (z : ℝ×ℝ) : 0≤v z := by rw [vs]; split_ifs <;> norm_num
  have vm := joint_abt_rate_window_weight_measurable b d
  have vi := joint_abt_rate_window_weight_integrable b d bp bd
  have sm : MeasurableSet S := measurable_fst measurableSet_Ioc
  have dm : 0<d := bp.trans_le bd
  have ld : 0≤log (d/b) :=
    log_nonneg ((le_div_iff₀ bp).mpr (by simpa using bd))
  have mass : (μ S).toReal=log (d/b) := by
    change (jointABTPlanarTail 0 (Prod.fst ⁻¹' Ioc b d)).toReal=_
    rw [← Measure.map_apply measurable_fst measurableSet_Ioc,joint_abt_planar_full_fst,
      joint_abt_scale_Ioc b d bp bd,ENNReal.toReal_ofReal ld]
  have deficit (s : ℝ) :
      (∫ z,1-exp (-(s*v z)) ∂μ)=(1-exp (-s))*log (d/b) := by
    have H (z : ℝ×ℝ) : 1-exp (-(s*v z)) =
        S.indicator (fun _ => 1-exp (-s)) z := by
      by_cases h : z∈S <;> simp [vs,h,Set.indicator_apply]
    simp_rw [H]
    rw [integral_indicator sm,integral_const,Measure.real_def,Measure.restrict_apply_univ,mass]
    simp only [smul_eq_mul]
    ring
  have expectation (n : ℕ) :
      (∫ q,F n q ∂jointABTPlanarLaw)=
        exp (-(∫ z,D z ∂μ))*exp (-((1-exp (-(n:ℝ)))*log (d/b))) := by
    let V := fun z => (n:ℝ)*v z
    have vm' : Measurable V := measurable_const.mul vm
    have vn' : ∀ z,0≤V z := fun z => mul_nonneg (Nat.cast_nonneg _) (vn z)
    have vi' : Integrable V μ := vi.const_mul _
    have sep' (z : ℝ×ℝ) : w z=0 ∨ V z=0 := by
      by_cases h : z∈S
      · exact Or.inl (sep z h)
      · exact Or.inr (by simp [V,vs,h])
    have E (q : JointABTPlanarConfiguration) :
        F n q=exp (-jointABTGlobalLoad w q)*exp (-jointABTGlobalLoad V q) := by
      unfold F V
      rw [joint_abt_global_load_scale,neg_mul]
    simp_rw [E]
    rw [joint_abt_disjoint_support_joint_laplace w V wm vm' wn vn' wi vi' sep']
    unfold V
    rw [deficit]
  have Fm (n : ℕ) : Measurable (F n) := by
    unfold F
    exact (continuous_exp.measurable.comp (joint_abt_global_load_measurable w wm wn).neg).mul
      (continuous_exp.measurable.comp (measurable_const.mul (joint_abt_global_load_measurable v vm vn)))
  have xx (q : JointABTPlanarConfiguration) : 0≤jointABTGlobalLoad v q :=
    tsum_nonneg (fun _ => Finset.sum_nonneg (fun i _ => vn _))
  have ww (q : JointABTPlanarConfiguration) : 0≤jointABTGlobalLoad w q :=
    tsum_nonneg (fun _ => Finset.sum_nonneg (fun i _ => wn _))
  have small (C : ℝ) (CP : 0<C) :
      Tendsto (fun n : ℕ => exp (-(n:ℝ)*C)) atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ => C*(n:ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos CP).mpr tendsto_natCast_atTop_atTop
    have H' := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp H)
    convert H' using 1
    ext n
    change exp (-(n:ℝ)*C)=exp (-(C*(n:ℝ)))
    congr 1
    ring
  have lim : Tendsto (fun n : ℕ => ∫ q,F n q ∂jointABTPlanarLaw)
      atTop (𝓝 (∫ q, exp (-jointABTGlobalLoad w q)*
        (if jointABTGlobalLoad v q=0 then 1 else 0) ∂jointABTPlanarLaw)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (.of_forall (fun n => (Fm n).aestronglyMeasurable)) ?_ (integrable_const 1) ?_
    · exact .of_forall (fun n => .of_forall fun q => by
        unfold F
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (exp_pos _).le,abs_of_nonneg (exp_pos _).le]
        exact mul_le_one₀ (exp_le_one_iff.mpr (neg_nonpos.mpr (ww q))) (exp_pos _).le
          (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (Nat.cast_nonneg n)) (xx q))))
    · refine .of_forall fun q => ?_
      by_cases h : jointABTGlobalLoad v q=0
      · simp [F,h]
      · simpa only [F,h,if_false] using
          (small (jointABTGlobalLoad v q) (lt_of_le_of_ne (xx q) (fun e => h e.symm))).const_mul
            (exp (-jointABTGlobalLoad w q))
  have target : Tendsto (fun n : ℕ => ∫ q,F n q ∂jointABTPlanarLaw)
      atTop (𝓝 (exp (-(∫ z,D z ∂μ))*(b/d))) := by
    simp_rw [expectation]
    have h := (small 1 zero_lt_one).const_sub 1
    simp only [mul_one,sub_zero] at h
    have H := (continuous_exp.continuousAt.tendsto.comp
      ((h.mul_const (log (d/b))).neg)).const_mul (exp (-(∫ z,D z ∂μ)))
    have V : exp (-log (d/b))=b/d := by rw [exp_neg,exp_log (div_pos dm bp),inv_div]
    simpa only [one_mul,V,Function.comp_apply] using H
  exact tendsto_nhds_unique lim target

end
end Erdos708
