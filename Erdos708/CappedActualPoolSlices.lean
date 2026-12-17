import Erdos708.CappedActualAtoms
namespace Erdos708
open Finset
theorem capped_extract_reciprocal_mass {ι : Type*} (P : Finset ι)
    (w : ι → ℝ) (a e : ℝ) (an : 0 ≤ a) (en : 0 ≤ e)
    (hw : ∀ p ∈ P, w p ≤ e) (hP : a ≤ ∑ p ∈ P, w p) :
    ∃ Q ⊆ P, a ≤ (∑ p ∈ Q, w p) ∧ (∑ p ∈ Q, w p) ≤ a+e := by
  classical
  induction P using Finset.induction_on with
  | empty => exact ⟨∅, Subset.rfl, hP, by simp only [sum_empty] at *; linarith⟩
  | @insert p P hp ih =>
    by_cases h : a ≤ ∑ x ∈ P, w x
    · obtain ⟨Q,hQ,hQa,hQe⟩ := ih (fun q hq => hw q (mem_insert_of_mem hq)) h
      exact ⟨Q,hQ.trans (subset_insert _ _),hQa,hQe⟩
    · refine ⟨insert p P,Subset.rfl,hP,?_⟩
      rw [sum_insert hp]
      linarith only [lt_of_not_ge h,hw p (mem_insert_self _ _)]

theorem capped_small_prime_pool_slice (P : Finset ℕ) (U : ℕ) (a : ℝ)
    (hu : 0 < U) (an : 0 ≤ a) (low : ∀ p ∈ P, U < p)
    (mass : a ≤ ∑ p ∈ P, 1/(p:ℝ)) :
    ∃ Q ⊆ P, a ≤ (∑ p ∈ Q, 1/(p:ℝ)) ∧ (∑ p ∈ Q, 1/(p:ℝ)) ≤ a+1/(U:ℝ) := by
  refine capped_extract_reciprocal_mass P _ a _ an (by positivity) ?_ mass
  intro p hp
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hu) (by exact_mod_cast (low p hp).le)
end Erdos708
