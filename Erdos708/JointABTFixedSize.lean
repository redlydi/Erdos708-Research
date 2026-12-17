import Erdos708.JointABTPlanarConfiguration
namespace Erdos708
open MeasureTheory Set Real Finset
open scoped ENNReal
noncomputable section

/-- Almost surely the full chart configuration has no point at a
prescribed size. This is a fixed-size null statement. -/
theorem joint_abt_planar_no_fixed_size (a : ℝ) :
    ∀ᵐ q ∂jointABTPlanarLaw, ∀ (k : ℤ) (i : Fin (q k).1), ((q k).2 i).2 ≠ a := by
  classical
  let S : Set (ℝ×ℝ) := Prod.snd ⁻¹' ({a} : Set ℝ)
  let f : ℝ×ℝ → ℝ≥0∞ := S.indicator (fun _ => 1)
  have sm : MeasurableSet S := measurable_snd (measurableSet_singleton a)
  have fm : Measurable f := measurable_const.indicator sm
  have nm : jointABTPlanarTail 0 S = 0 := by
    change jointABTPlanarTail 0 (Prod.snd ⁻¹' ({a} : Set ℝ)) = 0
    rw [← Measure.map_apply measurable_snd (measurableSet_singleton a),
      joint_abt_planar_tail_snd]
    exact (withDensity_absolutelyContinuous _ _).trans
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self) (measure_singleton a)
  let g : ABTChart (ℝ×ℝ) → ℝ≥0∞ := fun z => ∑ i, f (z.2 i)
  have gm : Measurable g := by
    intro A hA
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet ((fun x : Fin n → ℝ×ℝ => ∑ i, f (x i)) ⁻¹' A)
    exact (Finset.measurable_sum _ fun i _ => fm.comp (measurable_pi_apply i)) hA
  have m : (∫⁻ q : JointABTPlanarConfiguration, ∑' k : ℤ, g (q k) ∂jointABTPlanarLaw) = 0 := by
    change (∫⁻ q : JointABTPlanarConfiguration, ∑' k : ℤ, ∑ i, f ((q k).2 i) ∂jointABTPlanarLaw) = 0
    rw [joint_abt_global_campbell f fm]
    unfold f
    rw [lintegral_indicator sm, lintegral_const, one_mul, Measure.restrict_apply_univ, nm]
  have mm : Measurable (fun q : JointABTPlanarConfiguration => ∑' k : ℤ, g (q k)) :=
    Measurable.ennreal_tsum (fun k => gm.comp (measurable_pi_apply k))
  have hz := (lintegral_eq_zero_iff mm).mp m
  filter_upwards [hz] with q hq k i
  intro eq
  have onef : f ((q k).2 i) = 1 := by simp [f,S,eq]
  have le : f ((q k).2 i) ≤ ∑' k : ℤ, g (q k) :=
    (Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => zero_le (f ((q k).2 j))) (Finset.mem_univ i)).trans
      (ENNReal.le_tsum k)
  rw [hq, onef] at le
  exact one_ne_zero (le_antisymm le bot_le)

end
end Erdos708
