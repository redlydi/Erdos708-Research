import Erdos708.JointABTCanonicalChartAverage
import Erdos708.JointStickSelectedTest
import Erdos708.JointStickActualCandidate

namespace Erdos708
open Finset MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section

/-- The selected canonical rank has the exact floor bound on every
path, not only in distribution. -/
theorem joint_abt_selected_stick_rank (c : ℝ) (cp : 0<c) (u : ℕ → ℝ)
    (un : ∀ i, 0≤u i ∧ u i≤1) (P : Finset ℕ)
    (pick : ∀ i∈P, c≤jointStickPart 1 u i) :
    P.card≤⌊1/c⌋₊ := by
  classical
  obtain ⟨N,hN⟩ := joint_stick_big_eventually_in_prefix 1 c u zero_le_one cp un
  have sub : P⊆(range N).filter (fun i => c≤jointStickPart 1 u i) :=
    fun i hi => mem_filter.mpr ⟨mem_range.mpr (hN i (pick i hi)),pick i hi⟩
  apply Nat.le_floor
  rw [le_div_iff₀ cp,mul_comm]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) cp.le).trans
    (joint_stick_truncated_rank 1 c u N zero_le_one un)

/-- The expected hinge given one actual path reduces to marked factorial
tests along that very path. Each used price comes from its own selected
slot and remains the same if that slot is used by another marginal. -/
theorem joint_abt_canonical_chart_average_of_stick {c : ℝ} (cp : 0<c) (cu : c≤1)
    (m : ℕ) (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (loc : Fin m → Icc c 1) (P : Finset ℕ) (sel : P ↪ Fin m)
    (u : ℕ → ℝ) (un : ∀ i, 0≤u i ∧ u i≤1)
    (pick : ∀ i, i ∈ P ↔ c≤jointStickPart 1 u i)
    (matchloc : ∀ p : P, (loc (sel p) : ℝ) = jointStickPart 1 u p.val)
    (K : ℕ) (bd : P.card≤K) (d : ℝ) :
    (∫ a : Fin m → Icc (0:ℝ) 1, max
      ((∑ p : P, (a (sel p) : ℝ))-d-1) 0 ∂Measure.pi (fun i => κ (loc i))) =
      ∑ j ∈ range (K+1),
        jointStickInfiniteTest j 1 u (jointStickMarkedTest cu j κ (jointActualDeltaPrice c j d)) /
          (j.factorial:ℝ) := by
  classical
  rw [joint_abt_canonical_chart_average cu m κ loc P sel K bd d]
  apply sum_congr rfl
  intro j hj
  congr 1
  let e : P ↪ ℕ := ⟨Subtype.val,Subtype.val_injective⟩
  let F := jointActualDeltaPrice c j d
  let f := jointStickMarkedTest cu j κ F
  have Pset : ∀ i, i ∈ Set.range e ↔ c≤jointStickPart 1 u i := by
    intro i
    rw [← pick]
    constructor
    · rintro ⟨a,rfl⟩
      exact a.property
    · intro hi
      exact ⟨⟨i,hi⟩,rfl⟩
  obtain ⟨_,supp,_⟩ := joint_stick_marked_test_properties cu j κ F ‖F‖ (norm_nonneg _)
    F.continuous.measurable (fun x => by simpa only [Real.norm_eq_abs] using F.norm_coe_le_norm x)
  rw [joint_stick_infinite_test_eq_selected j 1 c u zero_le_one cp un e Pset f supp]
  apply sum_congr rfl
  intro q hq
  let x (i : Fin j) := jointStickPart 1 u (e (q i))
  have loc_eq (i : Fin j) : (loc (sel (q i)) : ℝ)=x i := matchloc _
  have hx : x ∈ Set.univ.pi (fun _ : Fin j => Icc c 1) := by
    intro i _
    rw [← loc_eq]
    exact (loc (sel (q i))).property
  have no_clip (i : Fin j) :
      max c (min 1 (x i)) = (loc (sel (q i)) : ℝ) := by
    rw [← loc_eq, min_eq_right (loc (sel (q i))).property.2,
      max_eq_right (loc (sel (q i))).property.1]
  have no_clip' (i : Fin j) :
      (⟨max c (min 1 (x i)),le_max_left _ _,max_le cu (min_le_left _ _)⟩ : Icc c 1)
        = loc (sel (q i)) := Subtype.ext (no_clip i)
  change _ = jointStickMarkedTest cu j κ F x
  unfold jointStickMarkedTest
  rw [Set.indicator_of_mem hx]
  simp only [no_clip',F]

end
end Erdos708
