import Erdos708.JointABTPlanarConfiguration
import Erdos708.JointABTIndex

namespace Erdos708
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section

/-- Countable raw labels encoding a dyadic chart index and an entry number. -/
def jointABTPlanarLabel (i : ℕ) : ℤ × ℕ :=
  (Encodable.decode (α := ℤ × ℕ) i).getD (0,0)

def jointABTPlanarActive (q : JointABTPlanarConfiguration) (i : ℕ) : Prop :=
  Encodable.encode (jointABTPlanarLabel i) = i ∧
     (jointABTPlanarLabel i).2 < (q (jointABTPlanarLabel i).1).1

def jointABTPlanarPoint (i : ℕ) (q : JointABTPlanarConfiguration) : ℝ × ℝ :=
  if h : (jointABTPlanarLabel i).2 < (q (jointABTPlanarLabel i).1).1 then
    (q (jointABTPlanarLabel i).1).2 ⟨_,h⟩
  else (0,0)

theorem joint_abt_planar_label_encode (k : ℤ) (j : ℕ) :
    jointABTPlanarLabel (Encodable.encode (k,j)) = (k,j) := by
  simp [jointABTPlanarLabel]

theorem joint_abt_planar_active_encode (q : JointABTPlanarConfiguration)
    (k : ℤ) (j : ℕ) :
    jointABTPlanarActive q (Encodable.encode (k,j)) ↔ j < (q k).1 := by
  simp only [jointABTPlanarActive,joint_abt_planar_label_encode,true_and]

theorem joint_abt_planar_point_encode (q : JointABTPlanarConfiguration)
    (k : ℤ) (j : Fin (q k).1) :
    jointABTPlanarPoint (Encodable.encode (k,j.val)) q = (q k).2 j := by
  unfold jointABTPlanarPoint
  generalize he : jointABTPlanarLabel (Encodable.encode (k,j.val)) = p
  have hp := he.symm.trans (joint_abt_planar_label_encode k j.val)
  rw [hp]
  simp [j.isLt]

theorem joint_abt_planar_active_measurable (i : ℕ) :
    MeasurableSet {q | jointABTPlanarActive q i} := by
  let k := (jointABTPlanarLabel i).1
  let j := (jointABTPlanarLabel i).2
  have E : MeasurableSet {x : ABTChart (ℝ×ℝ) |
      Encodable.encode (jointABTPlanarLabel i) = i ∧ j < x.1} := by
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet {x : Fin n → ℝ×ℝ | Encodable.encode (jointABTPlanarLabel i) = i ∧ j < n}
    by_cases h : Encodable.encode (jointABTPlanarLabel i) = i ∧ j < n
    · convert (MeasurableSet.univ : MeasurableSet (univ : Set (Fin n → ℝ×ℝ))) using 1
      ext x; simp [h]
    · convert (MeasurableSet.empty : MeasurableSet (∅ : Set (Fin n → ℝ×ℝ))) using 1
      ext x; simp [h]
  exact (measurable_pi_apply k : Measurable (fun q : JointABTPlanarConfiguration => q k)) E

theorem joint_abt_planar_point_measurable (i : ℕ) :
    Measurable (jointABTPlanarPoint i) := by
  let k := (jointABTPlanarLabel i).1
  let j := (jointABTPlanarLabel i).2
  let E (x : ABTChart (ℝ×ℝ)) : ℝ×ℝ :=
    if h : j < x.1 then x.2 ⟨j,h⟩ else (0,0)
  have Emeas : Measurable E := by
    intro S hS
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet ((fun x : Fin n → ℝ×ℝ =>
      if h : j < n then x ⟨j,h⟩ else (0,0)) ⁻¹' S)
    by_cases h : j < n
    · simp only [dif_pos h]
      exact (measurable_pi_apply (⟨j,h⟩ : Fin n) : Measurable (fun x : Fin n → ℝ×ℝ => x ⟨j,h⟩)) hS
    · simp only [dif_neg h]
      exact measurable_const hS
  exact Emeas.comp (measurable_pi_apply k)

/-- Actual log-rate coordinate: anchor 1 corresponds to rate 1. -/
def jointABTPlanarLogRate (j : ℕ) (q : JointABTPlanarConfiguration) : ℝ :=
  1 + log (jointABTPlanarPoint j q).1

def jointABTPlanarOrdered (i : ℤ) (q : JointABTPlanarConfiguration) : ℝ×ℝ :=
  jointABTPlanarPoint (jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q) q

theorem joint_abt_planar_ordered_measurable (i : ℤ) :
    Measurable (jointABTPlanarOrdered i) :=
  joint_abt_selected_point_measurable jointABTPlanarPoint joint_abt_planar_point_measurable _
    (joint_abt_index_measurable jointABTPlanarLogRate
      (fun j => measurable_const.add (Real.measurable_log.comp (joint_abt_planar_point_measurable j).fst))
      jointABTPlanarActive joint_abt_planar_active_measurable i)

def jointABTPlanarX (i : ℤ) : JointABTPlanarConfiguration → ℝ :=
  jointABTCumulative (fun j q => (jointABTPlanarOrdered j q).2) i

theorem joint_abt_planar_X_measurable (i : ℤ) : Measurable (jointABTPlanarX i) :=
  joint_abt_cumulative_measurable _ (fun j => (joint_abt_planar_ordered_measurable j).snd) i

theorem joint_abt_planar_X_spacing (q : JointABTPlanarConfiguration) (i : ℤ)
    (finite : jointABTCumulativeENN (fun j q => (jointABTPlanarOrdered j q).2) i q ≠ ⊤)
    (pos : 0 ≤ (jointABTPlanarOrdered (i+1) q).2) :
    jointABTPlanarX (i+1) q-jointABTPlanarX i q = (jointABTPlanarOrdered (i+1) q).2 :=
  joint_abt_cumulative_spacing _ q i finite pos

end
end Erdos708
