import Mathlib.Combinatorics.Hall.Finite
import Erdos708.Prices

namespace Erdos708
open Finset

/-- REPORT §1. Lists already exclude the reserved points. The grouped
bounds hold on all subfamilies, including empty ones. -/
theorem grouped_hall_assignment {ι α β : Type*} [Finite ι] [DecidableEq α] [DecidableEq β]
    (J : Finset β) (group : ι → β) (V : ι → Finset α) (r : β → ℝ)
    (inside : ∀ i, group i ∈ J) (pos : ∀ j ∈ J, 0 ≤ r j) (budget : J.sum r ≤ 1)
    (localBound : ∀ j ∈ J, ∀ T : Finset ι, (∀ i ∈ T, group i = j) →
      (T.card:ℝ) ≤ r j * (T.biUnion V).card) :
    ∃ f : ι → α, Function.Injective f ∧ ∀ i, f i ∈ V i := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' V).mp
  intro S
  have e : (S.card:ℝ) = ∑ j ∈ J, ((S.filter fun i => group i = j).card:ℝ) := by
    simp only [← sum_boole]
    rw [sum_comm]
    simp [inside]
  have h (j : β) (hj : j ∈ J) :
      ((S.filter fun i => group i = j).card:ℝ) ≤ r j * (S.biUnion V).card := by
    refine (localBound j hj _ (fun i g => (mem_filter.mp g).2)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (pos j hj)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    obtain ⟨i,g,k⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,(mem_filter.mp g).1,k⟩
  have b := sum_le_sum h
  rw [← sum_mul] at b
  exact Nat.cast_le (α := ℝ) |>.mp (e.le.trans (b.trans
    (mul_le_of_le_one_left (Nat.cast_nonneg _) budget)))

end Erdos708
