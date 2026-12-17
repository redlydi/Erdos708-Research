import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Basic

namespace Erdos708
open Finset
variable {α : Type*} [DecidableEq α]

/-- Selecting up to k points of greatest valuation realizes the best
possible count at *every* nested prime-power level simultaneously. -/
theorem nested_repair (v : α → ℕ) (k : ℕ) (S : Finset α) :
    ∃ T ⊆ S, T.card ≤ k ∧ ∀ j : ℕ,
      (T.filter (fun x => j ≤ v x)).card = min k (S.filter (fun x => j ≤ v x)).card := by
  induction k generalizing S with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, by simp, by simp, by simp⟩
    obtain ⟨a, ha, maximal⟩ := S.exists_max_image v ne
    obtain ⟨T, sub, cost, levels⟩ := ih (S.erase a)
    have fresh : a ∉ T := fun h => (Finset.not_mem_erase a S) (sub h)
    refine ⟨insert a T, insert_subset ha (sub.trans (erase_subset a S)), ?_, ?_⟩
    · rw [card_insert_of_not_mem fresh]
      omega
    · intro j
      by_cases good : j ≤ v a
      · have rest : (S.filter (fun x => j ≤ v x)).card =
            ((S.erase a).filter (fun x => j ≤ v x)).card + 1 := by
          nth_rw 1 [← insert_erase ha]
          simp [filter_insert, good]
        simp only [filter_insert, if_pos good, card_insert_of_not_mem
          (show a ∉ T.filter (fun x => j ≤ v x) from fun h => fresh (mem_filter.mp h).1)]
        rw [levels, rest]
        omega
      · have none : S.filter (fun x => j ≤ v x) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro b hb h
          exact good (h.trans (maximal b hb))
        have none' : T.filter (fun x => j ≤ v x) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro b hb h
          exact good (h.trans (maximal b (mem_of_mem_erase (sub hb))))
        simp [filter_insert, good, none, none']

end Erdos708
