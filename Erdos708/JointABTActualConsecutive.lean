import Erdos708.JointABTConsecutiveDensityIntegral
import Erdos708.JointABTConsecutiveRecovery
import Erdos708.JointABTIndexChart

namespace Erdos708
open MeasureTheory Set Real Finset Filter
open scoped ENNReal
noncomputable section

/-- All consecutive cumulative positions of the actual planar model. -/
def jointABTActualConsecutiveTuple (n : ℕ) (i : ℤ)
    (q : JointABTPlanarConfiguration) : Fin (n+2)→ℝ :=
  jointABTChainTuple (fun j => jointABTPlanarX j q) n i

theorem joint_abt_actual_consecutive_tuple_measurable (n : ℕ) (i : ℤ) :
    Measurable (jointABTActualConsecutiveTuple n i) :=
  measurable_pi_lambda _ (fun j => joint_abt_planar_X_measurable (i+(j.val:ℤ)))

/-- Once the ordered-deletion sum has been identified with the
consecutive tuples of X on the full-measure good event, the actual
consecutive intensity is the verified ABT density. -/
theorem joint_abt_actual_consecutive_intensity_of_reindex (n : ℕ)
    (reindex : ∀ (g : (Fin (n+2)→ℝ)→ℝ≥0∞), Measurable g →
      ∀ᵐ q ∂jointABTPlanarLaw,
        abtOrderedDelete (n+1) (jointABTConsecutiveDeleteTest n g) q =
          ∑' i : ℤ, g (jointABTActualConsecutiveTuple n i q)) :
    Measure.sum (fun i : ℤ => jointABTPlanarLaw.map (jointABTActualConsecutiveTuple n i)) =
      volume.withDensity (jointABTConsecutiveDensity n) := by
  classical
  ext S hS
  let g : (Fin (n+2)→ℝ)→ℝ≥0∞ := S.indicator (fun _=>1)
  have gm : Measurable g := measurable_const.indicator hS
  calc
    _ = ∑' i : ℤ, jointABTPlanarLaw (jointABTActualConsecutiveTuple n i ⁻¹' S) := by
      rw [Measure.sum_apply _ hS]
      simp_rw [Measure.map_apply (joint_abt_actual_consecutive_tuple_measurable n _) hS]
    _ = ∫⁻ q, ∑' i : ℤ, g (jointABTActualConsecutiveTuple n i q) ∂jointABTPlanarLaw := by
      rw [lintegral_tsum (f:=fun i q => g (jointABTActualConsecutiveTuple n i q))
        (fun i => (gm.comp (joint_abt_actual_consecutive_tuple_measurable n i)).aemeasurable)]
      congr 1
      funext i
      unfold g
      simp only [← Set.indicator_comp_right]
      rw [lintegral_indicator
        ((joint_abt_actual_consecutive_tuple_measurable n i) hS)]
      simp only [Function.comp_apply,lintegral_const,one_mul,Measure.restrict_apply_univ]
    _ = ∫⁻ q, abtOrderedDelete (n+1) (jointABTConsecutiveDeleteTest n g) q ∂jointABTPlanarLaw :=
      lintegral_congr_ae (by
        filter_upwards [reindex g gm] with q hq
        exact hq.symm)
    _ = ∫⁻ b, g b ∂volume.withDensity (jointABTConsecutiveDensity n) :=
      joint_abt_ordered_mecke_has_consecutive_density n g gm
    _ = _ := by
      unfold g
      rw [lintegral_indicator hS,lintegral_const,one_mul,Measure.restrict_apply_univ]

end
end Erdos708
