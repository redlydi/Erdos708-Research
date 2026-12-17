import Erdos708.JointABTSumCollapseActual
import Erdos708.JointABTActualConsecutive
import Erdos708.JointABTGoodChain

namespace Erdos708
open MeasureTheory Set Real Finset Filter
open scoped ENNReal Topology
noncomputable section

/-- Local finiteness of active log-rates suffices for the actual finite raw
slot count on every positive finite rate window. -/
theorem joint_abt_slot_count_ne_top_of_log_finite (q : JointABTPlanarConfiguration)
    (logFinite : ∀ a b : ℝ, {j | jointABTPlanarActive q j ∧
      a ≤ jointABTPlanarLogRate j q ∧ jointABTPlanarLogRate j q ≤ b}.Finite)
    (b d : ℝ) (bp : 0 < b) :
    (∑' p : ABTSlot q,
      ENNReal.ofReal (jointABTRateWindowCountWeight b d (abtSlotPoint q p))) ≠ ⊤ := by
  classical
  let L : Set ℕ := {j | jointABTPlanarActive q j ∧
    1+log b ≤ jointABTPlanarLogRate j q ∧ jointABTPlanarLogRate j q ≤ 1+log d}
  let c := jointABTSlotCode q
  have ci : Function.Injective c := fun p p' h =>
    (jointABTActiveSlot q).injective (Subtype.ext h)
  let A : Set (ABTSlot q) := {p | (abtSlotPoint q p).1 ∈ Ioc b d}
  have sub : A ⊆ c ⁻¹' L := by
    intro p hp
    have H : b < (abtSlotPoint q p).1 ∧ (abtSlotPoint q p).1 ≤ d := hp
    have hc : jointABTPlanarLogRate (c p) q = 1+log (abtSlotPoint q p).1 := by
      unfold jointABTPlanarLogRate
      rw [show jointABTPlanarPoint (c p) q = abtSlotPoint q p from joint_abt_slot_code_point q p]
    change jointABTPlanarActive q (c p) ∧ _ ≤ jointABTPlanarLogRate (c p) q ∧
      jointABTPlanarLogRate (c p) q ≤ _
    rw [hc]
    exact ⟨((jointABTActiveSlot q) p).property,
      add_le_add_left (log_le_log bp H.1.le) 1,
      add_le_add_left (log_le_log (bp.trans H.1) H.2) 1⟩
  have fin : A.Finite := ((logFinite (1+log b) (1+log d)).preimage ci.injOn).subset sub
  let s := fin.toFinset
  rw [tsum_eq_sum (s := s)]
  · exact ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)
  · intro p hp
    have hp' : p ∉ A := by simpa [s] using hp
    change (abtSlotPoint q p).1 ∉ Set.Ioc b d at hp'
    change ENNReal.ofReal (if (abtSlotPoint q p).1 ∈ Ioc b d then (1:ℝ) else 0) = 0
    rw [if_neg hp',ENNReal.ofReal_zero]

/-- Every a.e. good actual chain gives the unconditional ordered
consecutive point intensity by the determinant-one Mecke calculation. -/
theorem joint_abt_actual_consecutive_intensity_of_good (n : ℕ)
    (good :
      ∀ᵐ q ∂jointABTPlanarLaw,
      (∀ j, jointABTPlanarActive q j → 0 < (jointABTPlanarPoint j q).1 ∧
        0 < (jointABTPlanarPoint j q).2) ∧
      (∀ u v : ℝ, {j | jointABTPlanarActive q j ∧
        u ≤ jointABTPlanarLogRate j q ∧ jointABTPlanarLogRate j q ≤ v}.Finite) ∧
      Set.range (fun i => jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q) =
        {j | jointABTPlanarActive q j} ∧
      StrictAnti (fun i => (jointABTPlanarOrdered i q).1) ∧
      (∀ i, jointABTCumulativeENN (fun j q' => (jointABTPlanarOrdered j q').2) i q ≠ ⊤)) :
    Measure.sum (fun i : ℤ => jointABTPlanarLaw.map (jointABTActualConsecutiveTuple n i)) =
      volume.withDensity (jointABTConsecutiveDensity n) := by
  apply joint_abt_actual_consecutive_intensity_of_reindex n
  intro g gm
  filter_upwards [good] with q H
  obtain ⟨pos,lf,cover,ord,fin⟩ := H
  have slot (p : ABTSlot q) : 0 < (abtSlotPoint q p).1 ∧ 0 < (abtSlotPoint q p).2 := by
    rw [← joint_abt_slot_code_point]
    exact pos _ ((jointABTActiveSlot q) p).property
  exact (joint_abt_ordered_delete_actual_chain_sum q cover ord
      (fun p => (slot p).1) (fun p => (slot p).2.le) fin
      (joint_abt_slot_count_ne_top_of_log_finite q lf) n g).trans
    (joint_abt_shifted_chain_sum q n g)


/-- The actual ordered cumulative-position chain has the parameter-one ABT
consecutive-point intensity, without any remaining structural premise. -/
theorem joint_abt_actual_consecutive_intensity (n : ℕ) :
    Measure.sum (fun i : ℤ => jointABTPlanarLaw.map (jointABTActualConsecutiveTuple n i)) =
      volume.withDensity (jointABTConsecutiveDensity n) := by
  apply joint_abt_actual_consecutive_intensity_of_good n
  filter_upwards [joint_abt_planar_chain_good] with q H
  exact ⟨H.1,H.2.1,H.2.2.2.1,H.2.2.2.2.1,H.2.2.2.2.2.1⟩

end
end Erdos708
