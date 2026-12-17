import Erdos708.JointStickInfiniteLimit

namespace Erdos708
open Finset MeasureTheory
noncomputable section

/-- Uniform ratios stay uniform if expressed as the fraction broken
off instead of the fraction retained. -/
theorem joint_stick_uniform_reflection :
    MeasurePreserving (fun x : ℝ => 1-x) jointStickUniform jointStickUniform := by
  let f (x : ℝ) := 1-x
  have minus : MeasurePreserving (fun x : ℝ => -x) volume volume := by
    refine ⟨measurable_id.neg,?_⟩
    simpa using Real.smul_map_volume_mul_left (show (-1:ℝ) ≠ 0 by norm_num)
  have mp : MeasurePreserving f (volume : Measure ℝ) volume := by
    simpa only [f,sub_eq_add_neg,Function.comp_def] using
      (measurePreserving_add_left (volume : Measure ℝ) (1:ℝ)).comp minus
  have pre : f ⁻¹' Set.Ioo (0:ℝ) 1 = Set.Ioo 0 1 := by
    ext x
    simp only [Set.mem_preimage,Set.mem_Ioo,f]
    constructor <;> rintro ⟨hl,hu⟩ <;> exact ⟨by linarith, by linarith⟩
  have pres : MeasurePreserving f (volume.restrict (f ⁻¹' Set.Ioo (0:ℝ) 1))
      (volume.restrict (Set.Ioo (0:ℝ) 1)) :=
    mp.restrict_preimage (s := Set.Ioo (0:ℝ) 1) measurableSet_Ioo
  rw [pre] at pres
  exact pres

/-- Coordinatewise reflection preserves the actual infinite uniform law. -/
theorem joint_stick_infinite_reflection :
    MeasurePreserving (fun u : ℕ → ℝ => fun i => 1-u i)
      jointStickInfiniteLaw jointStickInfiniteLaw := by
  let f (x : ℝ) := 1-x
  let g (u : ℕ → ℝ) := fun i => f (u i)
  have gm : Measurable g := measurable_pi_lambda _ (fun i =>
    joint_stick_uniform_reflection.measurable.comp (measurable_pi_apply i))
  refine ⟨gm,?_⟩
  change jointStickInfiniteLaw.map g = Measure.infinitePi (fun _ : ℕ => jointStickUniform)
  apply Measure.eq_infinitePi
  intro I T Tm
  have pre : g ⁻¹' (↑I : Set ℕ).pi T = (↑I : Set ℕ).pi (fun i => f ⁻¹' T i) := by
    ext u
    rfl
  rw [Measure.map_apply gm (MeasurableSet.pi I.finite_toSet.countable (fun i hi => Tm i hi)),pre]
  rw [jointStickInfiniteLaw,Measure.infinitePi_pi (fun _ : ℕ => jointStickUniform)
    (fun i hi => (Tm i hi).preimage joint_stick_uniform_reflection.measurable)]
  apply prod_congr rfl
  intro i hi
  rw [← Measure.map_apply joint_stick_uniform_reflection.measurable (Tm i hi),
    joint_stick_uniform_reflection.map_eq]

end
end Erdos708
