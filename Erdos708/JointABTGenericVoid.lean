import Erdos708.JointABTGlobalLaplace
import Erdos708.JointABTActualTail

namespace Erdos708
open MeasureTheory Set Real Finset Filter
open scoped ENNReal Topology
noncomputable section

def jointABTSetWeight (S : Set (ℝ×ℝ)) : ℝ×ℝ→ℝ := S.indicator (fun _=>1)

def jointABTPlanarVoid (S : Set (ℝ×ℝ)) : Set JointABTPlanarConfiguration :=
  {q | ∀ k : ℤ, ∀ i : Fin (q k).1, (q k).2 i∉S}

theorem joint_abt_set_weight_measurable {S : Set (ℝ×ℝ)} (sm : MeasurableSet S) :
    Measurable (jointABTSetWeight S) := measurable_const.indicator sm

theorem joint_abt_set_weight_nonnegative (S : Set (ℝ×ℝ)) (x : ℝ×ℝ) :
    0≤jointABTSetWeight S x := by
  classical
  by_cases hx : x∈S <;> simp [jointABTSetWeight,hx,Set.indicator_apply]

theorem joint_abt_set_weight_integrable {S : Set (ℝ×ℝ)} (sm : MeasurableSet S)
    (sf : jointABTPlanarTail 0 S < ⊤) :
    Integrable (jointABTSetWeight S) (jointABTPlanarTail 0) :=
  (integrable_indicator_iff sm).mpr (integrableOn_const.mpr (.inr sf))

theorem joint_abt_planar_void_measurable {S : Set (ℝ×ℝ)} (sm : MeasurableSet S) :
    MeasurableSet (jointABTPlanarVoid S) := by
  rw [show jointABTPlanarVoid S = (⋂ k : ℤ,{q : JointABTPlanarConfiguration |
    ∀ i : Fin (q k).1, (q k).2 i∈Sᶜ}) by
    ext q
    simp [jointABTPlanarVoid]]
  apply MeasurableSet.iInter
  intro k
  exact (abt_chart_allin_measurable sm.compl).preimage (measurable_pi_apply k)

theorem joint_abt_zero_set_load_iff (S : Set (ℝ×ℝ)) (q : JointABTPlanarConfiguration)
    (summ : Summable (fun k : ℤ => jointABTChartLoad (jointABTSetWeight S) (q k))) :
    jointABTGlobalLoad (jointABTSetWeight S) q=0 ↔ q∈jointABTPlanarVoid S := by
  classical
  constructor
  · intro load k i hit
    have low : (1:ℝ)≤jointABTChartLoad (jointABTSetWeight S) (q k) := by
      unfold jointABTChartLoad
      simpa [jointABTSetWeight,Set.indicator_apply,hit] using
        (Finset.single_le_sum (f:=fun i => jointABTSetWeight S ((q k).2 i))
          (fun _ _ => joint_abt_set_weight_nonnegative _ _) (Finset.mem_univ i))
    have upp := summ.le_tsum k (fun j _ => Finset.sum_nonneg
      (fun _ _ => joint_abt_set_weight_nonnegative _ _))
    exact (not_le_of_gt (zero_lt_one : (0:ℝ)<1))
      (low.trans (upp.trans_eq load))
  · intro h
    unfold jointABTGlobalLoad jointABTChartLoad
    have h0 (k : ℤ) (i : Fin (q k).1) : jointABTSetWeight S ((q k).2 i)=0 := by
      simp [jointABTSetWeight,Set.indicator_apply,h k i]
    simp_rw [h0,Finset.sum_const_zero,tsum_zero]

/-- Every measurable finite-intensity planar set has the exact Poisson
void probability under the actual countable configuration. -/
theorem joint_abt_planar_void_probability {S : Set (ℝ×ℝ)} (sm : MeasurableSet S)
    (sf : jointABTPlanarTail 0 S < ⊤) :
    jointABTPlanarLaw (jointABTPlanarVoid S)=ENNReal.ofReal (exp (-(jointABTPlanarTail 0 S).toReal)) := by
  classical
  let V := jointABTSetWeight S
  let M := (jointABTPlanarTail 0 S).toReal
  let Q := JointABTPlanarConfiguration
  let E := jointABTPlanarVoid S
  have em : MeasurableSet E := joint_abt_planar_void_measurable sm
  let F (n : ℕ) (q : Q) := exp (-(n:ℝ)*jointABTGlobalLoad V q)
  have vn := joint_abt_set_weight_nonnegative S
  have vm := joint_abt_set_weight_measurable sm
  have vi := joint_abt_set_weight_integrable sm sf
  have expectation (n : ℕ) :
      (∫ q,F n q ∂jointABTPlanarLaw)=exp (-((1-exp (-(n:ℝ)))*M)) := by
    let W := fun z => (n:ℝ)*V z
    have e (q : Q) : F n q=exp (-jointABTGlobalLoad W q) := by
      unfold F W
      rw [joint_abt_global_load_scale,neg_mul]
    simp_rw [e]
    rw [joint_abt_global_laplace W (measurable_const.mul vm)
      (fun z => mul_nonneg (Nat.cast_nonneg _) (vn z)) (vi.const_mul _)]
    have I (z : ℝ×ℝ) : 1-exp (-W z) =
        S.indicator (fun _ => 1-exp (-(n:ℝ))) z := by
      by_cases h : z∈S <;> simp [W,V,jointABTSetWeight,Set.indicator_apply,h]
    simp_rw [I]
    rw [integral_indicator sm,integral_const,Measure.real_def,Measure.restrict_apply_univ]
    simp [M,mul_comm]
  have Fm (n : ℕ) : Measurable (F n) := by
    unfold F
    exact continuous_exp.measurable.comp
      (measurable_const.mul (joint_abt_global_load_measurable V vm vn))
  have small (C : ℝ) (cp : 0<C) :
      Tendsto (fun n : ℕ => exp (-(n:ℝ)*C)) atTop (𝓝 0) := by
    have H : Tendsto (fun n : ℕ => C*(n:ℝ)) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos cp).mpr tendsto_natCast_atTop_atTop
    have H' := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp H)
    convert H' using 1
    ext n
    change exp (-(n:ℝ)*C)=exp (-(C*(n:ℝ)))
    congr 1
    ring
  have hlim : Tendsto (fun n : ℕ => ∫ q,F n q ∂jointABTPlanarLaw)
      atTop (𝓝 (∫ q,E.indicator (fun _ => (1:ℝ)) q ∂jointABTPlanarLaw)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (.of_forall fun n => (Fm n).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · exact .of_forall fun n => .of_forall fun q => by
        have nonneg : 0≤jointABTGlobalLoad V q := tsum_nonneg
          (fun _ => Finset.sum_nonneg fun _ _ => vn _)
        unfold F
        rw [Real.norm_eq_abs,abs_of_nonneg (exp_pos _).le,exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) nonneg
    · filter_upwards [joint_abt_global_load_summable_ae V vm vn vi] with q summ
      by_cases hq : q∈E
      · have hz := (joint_abt_zero_set_load_iff S q summ).mpr hq
        change jointABTGlobalLoad V q=0 at hz
        simp [F,hz,hq,E]
      · have hz : jointABTGlobalLoad V q ≠ 0 :=
          fun e => hq ((joint_abt_zero_set_load_iff S q summ).mp e)
        have hp : 0<jointABTGlobalLoad V q := lt_of_le_of_ne (tsum_nonneg
          (fun _ => Finset.sum_nonneg fun _ _ => vn _)) (fun e => hz e.symm)
        simpa [E,F,hq] using small (jointABTGlobalLoad V q) hp
  have lim2 : Tendsto (fun n : ℕ => ∫ q,F n q ∂jointABTPlanarLaw)
      atTop (𝓝 (exp (-M))) := by
    simp_rw [expectation]
    have H := small 1 zero_lt_one
    simp only [mul_one] at H
    simpa only [sub_zero,one_mul] using
      continuous_exp.continuousAt.tendsto.comp (((H.const_sub 1).mul_const M).neg)
  have eq := tendsto_nhds_unique hlim lim2
  rw [integral_indicator em,integral_const,Measure.real_def,Measure.restrict_apply_univ,
    smul_eq_mul,mul_one] at eq
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μ:=jointABTPlanarLaw) E),eq]

end
end Erdos708
