import Erdos708.JointABTChartPartition
import Erdos708.ABTFinitePoissonPGF
import Mathlib.Probability.ProductMeasure

namespace Erdos708
open MeasureTheory Set Real Finset
open scoped ENNReal
noncomputable section

/-- Countably many independent finite Poisson configurations on the
dyadic rate charts. Each coordinate has the normalized planar law. -/
abbrev JointABTPlanarConfiguration := ℤ → ABTChart (ℝ×ℝ)

def jointABTPlanarChartLaw (k : ℤ) : Measure (ABTChart (ℝ×ℝ)) :=
  abtFinitePoissonChart (Real.toNNReal (log 2)) (jointABTPlanarChartMeasure k)

instance joint_abt_planar_chart_law_probability (k : ℤ) :
    IsProbabilityMeasure (jointABTPlanarChartLaw k) := by
  unfold jointABTPlanarChartLaw
  infer_instance

def jointABTPlanarLaw : Measure JointABTPlanarConfiguration :=
  Measure.infinitePi jointABTPlanarChartLaw

instance joint_abt_planar_law_probability : IsProbabilityMeasure jointABTPlanarLaw := by
  unfold jointABTPlanarLaw
  infer_instance

theorem joint_abt_planar_law_restrict (J : Finset ℤ) :
    jointABTPlanarLaw.map J.restrict = Measure.pi (fun k : J => jointABTPlanarChartLaw k) := by
  exact Measure.infinitePi_map_restrict _

theorem joint_abt_planar_law_eval (k : ℤ) :
    jointABTPlanarLaw.map (fun q : JointABTPlanarConfiguration => q k)=jointABTPlanarChartLaw k := by
  classical
  let S : Finset ℤ := {k}
  let j : S := ⟨k,by simp [S]⟩
  have E : (fun q : JointABTPlanarConfiguration => q k) =
      (fun z : S → ABTChart (ℝ×ℝ) => z j) ∘ S.restrict := rfl
  have hj : Measurable (fun z : S → ABTChart (ℝ×ℝ) => z j) := measurable_pi_apply j
  have hs : Measurable (S.restrict : JointABTPlanarConfiguration → (S → ABTChart (ℝ×ℝ))) := measurable_restrict S
  rw [E,← Measure.map_map hj hs,
    joint_abt_planar_law_restrict]
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply j) hA]
  change Measure.pi (fun l : S => jointABTPlanarChartLaw l) (Function.eval j ⁻¹' A) =
      jointABTPlanarChartLaw (j:ℤ) A
  rw [← Set.univ_pi_update_univ, Measure.pi_pi,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have he : (∏ l ∈ Finset.univ.erase j,
      jointABTPlanarChartLaw (l:ℤ)
        (Function.update (fun _ : S => (univ : Set (ABTChart (ℝ×ℝ)))) j A l))=1 := by
    exact prod_eq_one (fun l hl => by simp [Function.update_of_ne (ne_of_mem_erase hl)])
  simp only [Function.update_self,he,mul_one]

private theorem abt_planar_chart_test_measurable (f : ℝ×ℝ→ℝ≥0∞) (hf : Measurable f) :
    Measurable (fun z : ABTChart (ℝ×ℝ) => ∑ i, f (z.2 i)) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet ((fun x : Fin n → ℝ×ℝ => ∑ i, f (x i)) ⁻¹' S)
  exact (Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)) hS

/-- Campbell's identity for the full sigma-finite planar configuration,
obtained by taking the sum of the verified finite chart identities. -/
theorem joint_abt_global_campbell (f : ℝ×ℝ→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q : JointABTPlanarConfiguration, ∑' k : ℤ, ∑ i, f ((q k).2 i) ∂jointABTPlanarLaw) =
      ∫⁻ z, f z ∂jointABTPlanarTail 0 := by
  let g : ABTChart (ℝ×ℝ)→ℝ≥0∞ := fun z => ∑ i, f (z.2 i)
  have gm : Measurable g := abt_planar_chart_test_measurable f hf
  change (∫⁻ q : JointABTPlanarConfiguration, ∑' k : ℤ, g (q k) ∂jointABTPlanarLaw)=_
  rw [lintegral_tsum (f:=fun k (q : JointABTPlanarConfiguration) => g (q k))
    (fun k => (gm.comp (measurable_pi_apply k)).aemeasurable),
    ← joint_abt_planar_intensity_sum, lintegral_sum_measure]
  congr 1
  funext k
  have hk : Measurable (fun q : JointABTPlanarConfiguration => q k) := measurable_pi_apply k
  rw [← lintegral_map gm hk,joint_abt_planar_law_eval,
    jointABTPlanarChartLaw,abt_finite_poisson_chart_campbell _ _ _ hf,
    jointABTPlanarChartMeasure,lintegral_smul_measure]
  let r : ℝ≥0∞ := ENNReal.ofReal (log 2)
  change r*(r⁻¹*(∫⁻ x in jointABTDyadicPlane k, f x ∂jointABTPlanarTail 0))=_
  rw [← mul_assoc,ENNReal.mul_inv_cancel,one_mul]
  · exact ne_of_gt (ENNReal.ofReal_pos.mpr (log_pos (by norm_num)))
  · exact ENNReal.ofReal_ne_top

/-- The expected number of projected y-points in a compact positive
interval is its logarithmic intensity; the actual count is finite a.e. -/
theorem joint_abt_global_y_locally_finite (a b : ℝ) (ap : 0<a) (ab : a≤b) :
    ∀ᵐ q ∂jointABTPlanarLaw,
      (∑' k : ℤ, ∑ i, if ((q k).2 i).2∈Ioc a b then (1:ℝ≥0∞) else 0)<⊤ := by
  classical
  let S : Set (ℝ×ℝ) := Prod.snd ⁻¹' Ioc a b
  have sM : MeasurableSet S := measurable_snd measurableSet_Ioc
  let f : ℝ×ℝ→ℝ≥0∞ := S.indicator (fun _ => 1)
  have fm : Measurable f := measurable_const.indicator sM
  have m : (∫⁻ q : JointABTPlanarConfiguration,
      ∑' k : ℤ, ∑ i, f ((q k).2 i) ∂jointABTPlanarLaw)<⊤ := by
    rw [joint_abt_global_campbell f fm]
    unfold f
    rw [lintegral_indicator sM,lintegral_const,one_mul,
      show (jointABTPlanarTail 0).restrict S univ=jointABTPlanarTail 0 S from Measure.restrict_apply_univ S]
    change jointABTPlanarTail 0 (Prod.snd ⁻¹' Ioc a b)<⊤
    rw [← Measure.map_apply measurable_snd measurableSet_Ioc,joint_abt_planar_tail_snd,
      joint_abt_scale_Ioc a b ap ab]
    exact ENNReal.ofReal_lt_top
  have mes : Measurable (fun q : JointABTPlanarConfiguration => ∑' k : ℤ, ∑ i, f ((q k).2 i)) :=
    Measurable.ennreal_tsum (fun k => (abt_planar_chart_test_measurable f fm).comp
      (measurable_pi_apply k))
  have ae : ∀ᵐ q ∂jointABTPlanarLaw, (∑' k : ℤ, ∑ i, f ((q k).2 i))<⊤ :=
    ae_lt_top mes m.ne
  filter_upwards [ae] with q hq
  have ee (z : ℝ×ℝ) : f z = if z.2∈Ioc a b then 1 else 0 := by
    by_cases hz : z.2∈Ioc a b
    · have h : z∈S := hz
      simp [f,h,hz]
    · have h : z∉S := hz
      simp [f,h,hz]
  simpa only [ee] using hq

end
end Erdos708
