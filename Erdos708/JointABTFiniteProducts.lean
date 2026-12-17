import Erdos708.JointABTPlanarConfiguration
import Mathlib.MeasureTheory.Integral.Pi

namespace Erdos708
open MeasureTheory Set Real Finset
noncomputable section

/-- Distinct dyadic Poisson charts have the stated finite independent
product law, expressed as expectation of a product of local tests. -/
theorem joint_abt_finite_chart_test_product
    (J : Finset ℤ) (g : ℤ → ABTChart (ℝ×ℝ) → ℝ)
    (gm : ∀ k, Measurable (g k)) :
    (∫ q, ∏ k ∈ J, g k (q k) ∂jointABTPlanarLaw) =
      ∏ k∈J, ∫ z, g k z ∂jointABTPlanarChartLaw k := by
  let G (q : J → ABTChart (ℝ×ℝ)) : ℝ := ∏ k : J, g k (q k)
  have GM : Measurable G :=
    Finset.measurable_prod _ (fun k _ => (gm k).comp (measurable_pi_apply k))
  have e (q : JointABTPlanarConfiguration) :
      G (J.restrict q)=∏ k∈J,g k (q k) := Finset.prod_attach J (fun k => g k (q k))
  simp_rw [← e]
  rw [← integral_map (Finset.measurable_restrict J).aemeasurable GM.aestronglyMeasurable,
    joint_abt_planar_law_restrict]
  let V (_ : J) : Type := ABTChart (ℝ×ℝ)
  let MS : (k : J) → MeasureSpace (V k) := fun k => ⟨jointABTPlanarChartLaw k⟩
  let Sig : ∀ k : J, @SigmaFinite (V k) (MS k).toMeasurableSpace (MS k).volume := fun k => by
    change SigmaFinite (jointABTPlanarChartLaw k)
    infer_instance
  have pm := @MeasureTheory.integral_fintype_prod_eq_prod ℝ _ J _ V (fun k z => g k z) MS Sig
  change (∫ z, G z ∂Measure.pi (fun k : J=>jointABTPlanarChartLaw k)) =
    ∏ k∈J, ∫ z, g k z ∂jointABTPlanarChartLaw k
  rw [show (∫ z, G z ∂Measure.pi (fun k : J=>jointABTPlanarChartLaw k)) =
      ∏ k : J, ∫ z, g k z ∂jointABTPlanarChartLaw k from pm]
  exact Finset.prod_attach J (fun k => ∫ z, g k z ∂jointABTPlanarChartLaw k)

end
end Erdos708
