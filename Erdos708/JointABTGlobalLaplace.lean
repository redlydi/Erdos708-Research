import Erdos708.JointABTFiniteProducts
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Erdos708
open MeasureTheory Set Filter Real Finset
open scoped Topology ENNReal
noncomputable section

def jointABTChartLoad (w : ℝ×ℝ→ℝ) (q : ABTChart (ℝ×ℝ)) : ℝ :=
  ∑ i, w (q.2 i)

private theorem abt_chart_real_load_measurable (w : ℝ×ℝ→ℝ) (wm : Measurable w) :
    Measurable (jointABTChartLoad w) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((fun x : Fin n → ℝ×ℝ => ∑ i, w (x i)) ⁻¹' S)
  exact (Finset.measurable_sum _ fun i _ => wm.comp (measurable_pi_apply i)) hS

/-- The nonnegative load on the countable planar chart model. It has
a summable defining series almost everywhere for integrable w. -/
def jointABTGlobalLoad (w : ℝ×ℝ→ℝ) (q : JointABTPlanarConfiguration) : ℝ :=
  ∑' k : ℤ, jointABTChartLoad w (q k)

theorem joint_abt_global_load_measurable (w : ℝ×ℝ→ℝ) (wm : Measurable w)
    (wn : ∀ x, 0≤w x) : Measurable (jointABTGlobalLoad w) := by
  let f (k : ℤ) (q : JointABTPlanarConfiguration) :=
    ENNReal.ofReal (jointABTChartLoad w (q k))
  have fe (q : JointABTPlanarConfiguration) : jointABTGlobalLoad w q=(∑' k, f k q).toReal := by
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    unfold jointABTGlobalLoad
    congr 1
    funext k
    exact (ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => wn _))).symm
  rw [show jointABTGlobalLoad w=(fun q => (∑' k,f k q).toReal) from funext fe]
  exact (Measurable.ennreal_tsum (fun k : ℤ => ENNReal.measurable_ofReal.comp
    ((abt_chart_real_load_measurable w wm).comp (measurable_pi_apply k)))).ennreal_toReal

theorem joint_abt_global_load_summable_ae
    (w : ℝ×ℝ→ℝ) (wm : Measurable w) (wn : ∀ x, 0≤w x)
    (wi : Integrable w (jointABTPlanarTail 0)) :
    ∀ᵐ q ∂jointABTPlanarLaw, Summable (fun k : ℤ => jointABTChartLoad w (q k)) := by
  let f := fun z : ℝ×ℝ => ENNReal.ofReal (w z)
  have fm : Measurable f := ENNReal.measurable_ofReal.comp wm
  have E (q : JointABTPlanarConfiguration) (k : ℤ) :
      ∑ i, f ((q k).2 i)=ENNReal.ofReal (jointABTChartLoad w (q k)) := by
    unfold f jointABTChartLoad
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => wn _)]
  have lfin : (∫⁻ q : JointABTPlanarConfiguration,
      ∑' k : ℤ, ENNReal.ofReal (jointABTChartLoad w (q k)) ∂jointABTPlanarLaw)<⊤ := by
    simp_rw [← E]
    rw [joint_abt_global_campbell f fm]
    unfold f
    rw [← ofReal_integral_eq_lintegral_ofReal wi (ae_of_all _ wn)]
    exact ENNReal.ofReal_lt_top
  have M : Measurable (fun q : JointABTPlanarConfiguration =>
      ∑' k : ℤ, ENNReal.ofReal (jointABTChartLoad w (q k))) :=
    Measurable.ennreal_tsum (fun k => ENNReal.measurable_ofReal.comp
      ((abt_chart_real_load_measurable w wm).comp (measurable_pi_apply k)))
  filter_upwards [ae_lt_top M lfin.ne] with q lt
  have h := ENNReal.summable_toReal lt.ne
  have E' (k : ℤ) : (ENNReal.ofReal (jointABTChartLoad w (q k))).toReal=jointABTChartLoad w (q k) :=
    ENNReal.toReal_ofReal (Finset.sum_nonneg (fun _ _ => wn _))
  simpa only [E'] using h

private theorem abt_negative_exp_deficit_nonneg {u : ℝ} (un : 0≤u) :
    0≤1-exp (-u) :=
  sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr un))

private theorem abt_negative_exp_deficit_le {u : ℝ} :
    1-exp (-u)≤u := by
  have := add_one_le_exp (-u)
  linarith

private theorem abt_chart_laplace_real
    (w : ℝ×ℝ→ℝ) (wm : Measurable w) (wn : ∀ x, 0≤w x) (k : ℤ) :
    (∫ z, exp (-jointABTChartLoad w z) ∂jointABTPlanarChartLaw k)=
      exp (-(∫ z in jointABTDyadicPlane k, (1-exp (-w z)) ∂jointABTPlanarTail 0)) := by
  let h := fun z : ABTChart (ℝ×ℝ) => exp (-jointABTChartLoad w z)
  let d := fun z : ℝ×ℝ => exp (-w z)
  let μ := jointABTPlanarChartMeasure k
  let r : NNReal := Real.toNNReal (log 2)
  have p : 0<log 2 := log_pos (by norm_num)
  have re : (r:ℝ)=log 2 := Real.coe_toNNReal _ p.le
  have h1 (z : ABTChart (ℝ×ℝ)) : h z≤1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (Finset.sum_nonneg (fun _ _ => wn _)))
  have d1 (z : ℝ×ℝ) : d z≤1 := exp_le_one_iff.mpr (neg_nonpos.mpr (wn _))
  have hm : Measurable h := continuous_exp.measurable.comp
    (abt_chart_real_load_measurable w wm).neg
  have dm : Measurable d := continuous_exp.measurable.comp wm.neg
  have hi : Integrable h (jointABTPlanarChartLaw k) :=
    (MemLp.of_bound hm.aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (exp_pos _).le]; exact h1 z)).integrable le_top
  have di : Integrable d μ :=
    (MemLp.of_bound dm.aestronglyMeasurable 1 (.of_forall fun z => by
      rw [Real.norm_eq_abs,abs_of_nonneg (exp_pos _).le]; exact d1 z)).integrable le_top
  have main := abt_finite_poisson_chart_laplace r μ w wm wn
  change (∫⁻ z, ENNReal.ofReal (h z) ∂jointABTPlanarChartLaw k)=
      ENNReal.ofReal (exp ((r:ℝ)*((∫⁻ z, ENNReal.ofReal (d z) ∂μ).toReal-1))) at main
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun _ => (exp_pos _).le)),
    ← ofReal_integral_eq_lintegral_ofReal di (ae_of_all _ (fun _ => (exp_pos _).le)),
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => (exp_pos _).le))] at main
  have eh := (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg (fun _ => (exp_pos _).le)) (exp_pos _).le).mp main
  have hl : (r:ℝ≥0∞) • μ=(jointABTPlanarTail 0).restrict (jointABTDyadicPlane k) := by
    have e : (r:ℝ≥0∞)=ENNReal.ofReal (log 2) := rfl
    rw [e]
    unfold μ jointABTPlanarChartMeasure
    rw [smul_smul,ENNReal.mul_inv_cancel,one_smul]
    · exact ne_of_gt (ENNReal.ofReal_pos.mpr p)
    · exact ENNReal.ofReal_ne_top
  have ee : (∫ z in jointABTDyadicPlane k, 1-d z ∂jointABTPlanarTail 0)=
      (r:ℝ)*(1-∫ z,d z ∂μ) := by
    rw [←hl,integral_smul_measure,integral_sub (integrable_const _) di]
    simp
  change (∫ z,h z ∂jointABTPlanarChartLaw k)=exp (-(∫ z in jointABTDyadicPlane k,1-d z ∂jointABTPlanarTail 0))
  rw [eh,ee]
  congr 1
  ring

/-- Exact Laplace functional of the countable planar Poisson chart law
for a measurable nonnegative integrable weight. -/
theorem joint_abt_global_laplace
    (w : ℝ×ℝ→ℝ) (wm : Measurable w) (wn : ∀ x, 0≤w x)
    (wi : Integrable w (jointABTPlanarTail 0)) :
    (∫ q, exp (-jointABTGlobalLoad w q) ∂jointABTPlanarLaw)=
      exp (-(∫ z, 1-exp (-w z) ∂jointABTPlanarTail 0)) := by
  let D := fun z : ℝ×ℝ => 1-exp (-w z)
  have Dm : Measurable D := measurable_const.sub (continuous_exp.measurable.comp wm.neg)
  have Di : Integrable D (jointABTPlanarTail 0) := by
    apply wi.mono' Dm.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (abt_negative_exp_deficit_nonneg (wn z))]
    exact abt_negative_exp_deficit_le
  let F (J : Finset ℤ) (q : JointABTPlanarConfiguration) :=
    exp (-(∑ k∈J, jointABTChartLoad w (q k)))
  have fin (J : Finset ℤ) :
      (∫ q,F J q ∂jointABTPlanarLaw)=
      exp (-(∑ k∈J, ∫ z in jointABTDyadicPlane k, D z ∂jointABTPlanarTail 0)) := by
    unfold F
    simp only [← sum_neg_distrib,exp_sum]
    have prodEq := joint_abt_finite_chart_test_product J (fun _ z => exp (-jointABTChartLoad w z)) (fun _ =>
      continuous_exp.measurable.comp (abt_chart_real_load_measurable w wm).neg)
    rw [prodEq]
    simp_rw [abt_chart_laplace_real w wm wn]
    rfl
  have Fm (J : Finset ℤ) : Measurable (F J) :=
    continuous_exp.measurable.comp
      (Finset.measurable_sum _ (fun k _ => (abt_chart_real_load_measurable w wm).comp
        (measurable_pi_apply k))).neg
  have lim : Tendsto (fun J : Finset ℤ => ∫ q,F J q ∂jointABTPlanarLaw)
      atTop (𝓝 (∫ q,exp (-jointABTGlobalLoad w q) ∂jointABTPlanarLaw)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
      (.of_forall (fun J => (Fm J).aestronglyMeasurable)) ?_ (integrable_const 1) ?_
    · exact .of_forall (fun J => .of_forall (fun q => by
        unfold F
        rw [Real.norm_eq_abs,abs_of_nonneg (exp_pos _).le,exp_le_one_iff]
        exact neg_nonpos.mpr (Finset.sum_nonneg (fun k _ =>
          Finset.sum_nonneg (fun _ _ => wn _)))))
    · filter_upwards [joint_abt_global_load_summable_ae w wm wn wi] with q hq
      have h : Tendsto (fun J : Finset ℤ => ∑ k∈J,jointABTChartLoad w (q k))
          atTop (𝓝 (jointABTGlobalLoad w q)) := hq.hasSum
      exact continuous_exp.continuousAt.tendsto.comp h.neg
  have Di' : Integrable D (Measure.sum (fun k : ℤ => (jointABTPlanarTail 0).restrict (jointABTDyadicPlane k))) := by
    rwa [joint_abt_planar_intensity_sum]
  have S := hasSum_integral_measure Di'
  rw [joint_abt_planar_intensity_sum] at S
  have L : Tendsto (fun J : Finset ℤ => ∫ q,F J q ∂jointABTPlanarLaw)
      atTop (𝓝 (exp (-(∫ z, D z ∂jointABTPlanarTail 0)))) := by
    simp_rw [fin]
    have h : Tendsto (fun J : Finset ℤ => ∑ k∈J,∫ z in jointABTDyadicPlane k, D z ∂jointABTPlanarTail 0)
        atTop (𝓝 (∫ z,D z ∂jointABTPlanarTail 0)) := S
    exact continuous_exp.continuousAt.tendsto.comp h.neg
  exact tendsto_nhds_unique lim L

end
end Erdos708
