import Erdos708.JointABTIndexChart
import Erdos708.JointFiniteSharedMarking

namespace Erdos708
open MeasureTheory Set Real Finset Filter
open scoped ENNReal
noncomputable section

/-- Countable stratum records exact finite label sets of common and
extra gaps and the index of the last location below the unit cutoff. -/
abbrev JointABTSharedStratum := Finset ℤ × Finset ℤ × ℤ

def jointABTSharedStratumSet {Q : Type*}
    (common extra cut : ℤ → Q → Prop) (s : JointABTSharedStratum) : Set Q :=
  {q | (∀ i, common i q ↔ i∈s.1) ∧ (∀ i, extra i q ↔ i∈s.2.1) ∧
    (∀ i, cut i q ↔ i=s.2.2)}

private theorem abt_exact_band_pattern_measurable {Q : Type*} [MeasurableSpace Q]
    (p : ℤ→Q→Prop) (pm : ∀ i, MeasurableSet {q | p i q})
    (J : Finset ℤ) :
    MeasurableSet {q | ∀ i, p i q ↔ i∈J} := by
  classical
  rw [show {q | ∀ i, p i q ↔ i∈J}=
    ⋃ (_ : Unit), ⋂ i : ℤ, if i∈J then {q | p i q} else {q | p i q}ᶜ by
      ext q
      simp only [mem_setOf_eq,mem_iUnion,exists_const,mem_iInter]
      constructor
      · intro h i
        by_cases hi : i∈J
        · simpa only [if_pos hi,mem_setOf_eq] using (h i).mpr hi
        · simpa only [if_neg hi,mem_compl_iff,mem_setOf_eq] using fun hp => hi ((h i).mp hp)
      · intro h i
        by_cases hi : i∈J
        · exact ⟨fun _ => hi,fun _ => by simpa only [if_pos hi,mem_setOf_eq] using h i⟩
        · constructor
          · intro hp
            have hh : ¬p i q := by simpa only [if_neg hi,mem_compl_iff,mem_setOf_eq] using h i
            exact (hh hp).elim
          · exact fun h => (hi h).elim]
  apply MeasurableSet.iUnion
  intro _
  apply MeasurableSet.iInter
  intro i
  split_ifs
  · exact pm i
  · exact (pm i).compl

theorem joint_abt_shared_stratum_measurable {Q : Type*} [MeasurableSpace Q]
    (common extra cut : ℤ→Q→Prop)
    (cm : ∀ i, MeasurableSet {q | common i q})
    (em : ∀ i, MeasurableSet {q | extra i q})
    (km : ∀ i, MeasurableSet {q | cut i q}) (s : JointABTSharedStratum) :
    MeasurableSet (jointABTSharedStratumSet common extra cut s) := by
  classical
  exact (abt_exact_band_pattern_measurable common cm s.1).inter
    ((abt_exact_band_pattern_measurable extra em s.2.1).inter
      (by simpa only [Finset.mem_singleton] using
        abt_exact_band_pattern_measurable cut km {s.2.2}))

theorem joint_abt_shared_strata_disjoint {Q : Type*}
    (common extra cut : ℤ→Q→Prop) :
    Pairwise (fun s t : JointABTSharedStratum =>
      Disjoint (jointABTSharedStratumSet common extra cut s)
        (jointABTSharedStratumSet common extra cut t)) := by
  intro s t st
  rw [Set.disjoint_left]
  intro q hq hq'
  have C : s.1=t.1 := Finset.ext fun i => (hq.1 i).symm.trans (hq'.1 i)
  have E : s.2.1=t.2.1 := Finset.ext fun i => (hq.2.1 i).symm.trans (hq'.2.1 i)
  have K : s.2.2=t.2.2 := (hq'.2.2 s.2.2).mp ((hq.2.2 s.2.2).mpr rfl)
  exact st (Prod.ext C (Prod.ext E K))

/-- The good-event partition reduces countably variable finite marking
to the fixed finite Markov products. -/
theorem joint_abt_shared_strata_measure_sum {Q : Type*} [MeasurableSpace Q]
    (μ : Measure Q) (common extra cut : ℤ→Q→Prop)
    (cm : ∀ i, MeasurableSet {q | common i q})
    (em : ∀ i, MeasurableSet {q | extra i q})
    (km : ∀ i, MeasurableSet {q | cut i q})
    (good : ∀ᵐ q ∂μ, ∃ s, q∈jointABTSharedStratumSet common extra cut s) :
    Measure.sum (fun s => μ.restrict (jointABTSharedStratumSet common extra cut s))=μ := by
  classical
  rw [← Measure.restrict_iUnion (joint_abt_shared_strata_disjoint common extra cut)
    (joint_abt_shared_stratum_measurable common extra cut cm em km)]
  exact Measure.restrict_eq_self_of_ae_mem (good.mono (fun _ h => Set.mem_iUnion.mpr h))

/-- The terminal-cut event is measurable at every fixed index. -/
def jointABTCutEvent (k : ℤ) (q : JointABTPlanarConfiguration) : Prop :=
  jointABTPlanarX k q<1 ∧ 1≤jointABTPlanarX (k+1) q

theorem joint_abt_cut_event_measurable (k : ℤ) :
    MeasurableSet {q | jointABTCutEvent k q} :=
  (measurableSet_lt (joint_abt_planar_X_measurable k) measurable_const).inter
    (measurableSet_le measurable_const (joint_abt_planar_X_measurable (k+1)))

end
end Erdos708
