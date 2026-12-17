import Erdos708.JointABTPrefixRatios
import Erdos708.JointABTConsecutiveFinal
import Erdos708.JointABTStrictCut
import Erdos708.JointStickReflection
import Erdos708.JointABTConsecutiveRecovery

namespace Erdos708
open MeasureTheory Set Real Finset Filter
open scoped ENNReal Topology
noncomputable section

/-- Descending X locations immediately below the original unit cut. -/
def jointABTPlanarDescending (q : JointABTPlanarConfiguration) (k : ℕ) : ℝ :=
  jointABTPlanarX (jointABTPlanarStrictCut q-(k:ℤ)) q

def jointABTPlanarRatios (q : JointABTPlanarConfiguration) : ℕ → ℝ :=
  jointABTRatioSequence (jointABTPlanarDescending q) 1

/-- The actual breaks, including the first residual piece closing at one. -/
def jointABTPlanarStickRatios (q : JointABTPlanarConfiguration) (k : ℕ) : ℝ :=
  1-jointABTPlanarRatios q k

theorem joint_abt_planar_descending_measurable (k : ℕ) :
    Measurable (fun q => jointABTPlanarDescending q k) := by
  have E : Measurable (fun p : JointABTPlanarConfiguration × ℤ =>
      jointABTPlanarX (p.2-(k:ℤ)) p.1) :=
    measurable_from_prod_countable (fun l => joint_abt_planar_X_measurable (l-(k:ℤ)))
  have H := E.comp (measurable_id.prodMk joint_abt_planar_strict_cut_measurable)
  change Measurable (fun q : JointABTPlanarConfiguration =>
    jointABTPlanarX (jointABTPlanarStrictCut q-(k:ℤ)) q)
  exact H

theorem joint_abt_planar_ratios_measurable : Measurable jointABTPlanarRatios := by
  apply measurable_pi_iff.mpr
  intro k
  cases k with
  | zero => exact (joint_abt_planar_descending_measurable 0).div measurable_const
  | succ k =>
    exact (joint_abt_planar_descending_measurable (k+1)).div
      (joint_abt_planar_descending_measurable k)

theorem joint_abt_planar_stick_ratios_measurable : Measurable jointABTPlanarStickRatios :=
  joint_stick_infinite_reflection.measurable.comp joint_abt_planar_ratios_measurable

theorem joint_abt_planar_ratios_iid :
    jointABTPlanarLaw.map jointABTPlanarRatios = jointStickInfiniteLaw :=
  joint_abt_actual_ratios_infinite_iid jointABTPlanarLaw
    (fun q i => jointABTPlanarX i q) joint_abt_planar_X_measurable
    jointABTPlanarStrictCut joint_abt_planar_strict_cut_measurable 1
    (by norm_num) joint_abt_planar_strict_cut_ae joint_abt_actual_consecutive_intensity

/-- The exact independent uniform law of complementary actual ratios. -/
theorem joint_abt_planar_stick_ratios_iid :
    jointABTPlanarLaw.map jointABTPlanarStickRatios = jointStickInfiniteLaw := by
  change jointABTPlanarLaw.map ((fun u : ℕ → ℝ => fun k => 1-u k) ∘ jointABTPlanarRatios) = _
  rw [← Measure.map_map joint_stick_infinite_reflection.measurable
    joint_abt_planar_ratios_measurable,joint_abt_planar_ratios_iid,
    joint_stick_infinite_reflection.map_eq]

theorem joint_abt_planar_stick_ratios_mem_unit :
    ∀ᵐ q ∂jointABTPlanarLaw, ∀ k, 0 ≤ jointABTPlanarStickRatios q k ∧ jointABTPlanarStickRatios q k ≤ 1 := by
  filter_upwards [joint_abt_planar_chain_good,joint_abt_planar_strict_cut_ae] with q H C
  have p (i : ℤ) : 0 < jointABTPlanarX i q := H.2.2.2.2.2.2.1 i
  have s (k : ℕ) : 0 < jointABTPlanarDescending q k := p _
  have small : jointABTPlanarDescending q 0 < 1 := by
    simpa [jointABTPlanarDescending] using C.2.1
  have strict (k : ℕ) : jointABTPlanarDescending q (k+1) < jointABTPlanarDescending q k := by
    unfold jointABTPlanarDescending
    exact C.1 (by omega)
  intro k
  have ratios : 0 ≤ jointABTPlanarRatios q k ∧ jointABTPlanarRatios q k ≤ 1 := by
    cases k with
    | zero =>
      change 0 ≤ jointABTPlanarDescending q 0/1 ∧ jointABTPlanarDescending q 0/1 ≤ 1
      rw [div_one]
      exact ⟨(s 0).le,small.le⟩
    | succ k =>
      change 0 ≤ jointABTPlanarDescending q (k+1)/jointABTPlanarDescending q k ∧
        jointABTPlanarDescending q (k+1)/jointABTPlanarDescending q k ≤ 1
      exact ⟨div_nonneg (s (k+1)).le (s k).le,(div_le_one (s k)).mpr (strict k).le⟩
  change 0 ≤ 1-jointABTPlanarRatios q k ∧ 1-jointABTPlanarRatios q k ≤ 1
  exact ⟨sub_nonneg.mpr ratios.2,sub_le_self _ ratios.1⟩

theorem joint_abt_planar_stick_pieces_are_gaps :
    ∀ᵐ q ∂jointABTPlanarLaw,
      jointStickPart 1 (jointABTPlanarStickRatios q) 0 = 1-jointABTPlanarDescending q 0 ∧
      ∀ k, jointStickPart 1 (jointABTPlanarStickRatios q) (k+1) =
        jointABTPlanarDescending q k-jointABTPlanarDescending q (k+1) := by
  filter_upwards [joint_abt_planar_chain_good] with q H
  exact joint_abt_piece_actual_gap 1 _ (by norm_num) (fun k => H.2.2.2.2.2.2.1 _)


theorem joint_abt_planar_cut_eq_stratum
    (common extra : ℤ → JointABTPlanarConfiguration → Prop)
    (s : JointABTSharedStratum) (q : JointABTPlanarConfiguration)
    (hq : q ∈ jointABTSharedStratumSet common extra jointABTCutEvent s) :
    jointABTPlanarStrictCut q = s.2.2 :=
  (hq.2.2 _).mp (joint_abt_planar_strict_cut_spec q _ ((hq.2.2 s.2.2).mpr rfl))

theorem joint_abt_planar_stick_ratios_stratum
    (common extra : ℤ → JointABTPlanarConfiguration → Prop)
    (s : JointABTSharedStratum) (q : JointABTPlanarConfiguration)
    (hq : q ∈ jointABTSharedStratumSet common extra jointABTCutEvent s) :
    jointABTPlanarStickRatios q =
      fun k => 1-jointABTRatioSequence (fun j => jointABTPlanarX (s.2.2-(j:ℤ)) q) 1 k := by
  have h := joint_abt_planar_cut_eq_stratum common extra s q hq
  funext k
  change 1-jointABTRatioSequence (fun j => jointABTPlanarX (jointABTPlanarStrictCut q-(j:ℤ)) q) 1 k = _
  rw [h]

end
end Erdos708
