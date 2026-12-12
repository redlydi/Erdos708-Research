import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos708
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- Every nonempty subfamily has an element whose cost pays the excess.
A greatest-cost member can then pay at least as much. -/
private def Paid (x : ι → ℝ) (G : Finset ι) (budget : ℝ) : Prop :=
  ∀ D ⊆ G, D.Nonempty → ∃ i ∈ D, 2 * D.sum x - x i ≤ budget

private theorem put_in_smaller (x : ι → ℝ) {a : ι} {S G T : Finset ι}
    (outside : a ∉ S) (hx : ∀ i ∈ insert a S, 0 < x i)
    (dis : Disjoint G T) (un : G ∪ T = S)
    (pg : Paid x G (S.sum x)) (pt : Paid x T (S.sum x))
    (small : G.sum x ≤ T.sum x) :
    Disjoint (insert a G) T ∧ insert a G ∪ T = insert a S ∧
    Paid x (insert a G) ((insert a S).sum x) ∧ Paid x T ((insert a S).sum x) ∧
    (2 ≤ (insert a S).card → (insert a G).Nonempty ∧ T.Nonempty) := by
  subst S
  have xa := hx a (mem_insert_self ..)
  have oldpos : ∀ i ∈ G ∪ T, 0 < x i := fun i hi => hx i (mem_insert_of_mem hi)
  have notT : a ∉ T := fun ha => outside (mem_union_right G ha)
  refine ⟨Finset.disjoint_insert_left.mpr ⟨notT, dis⟩, by simp, ?_, ?_, ?_⟩
  · intro D sub ne
    rw [sum_insert outside]
    by_cases ha : a ∈ D
    · refine ⟨a, ha, ?_⟩
      have sub' : D.erase a ⊆ G := by
        intro i hi
        exact (mem_insert.mp (sub (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi)
      have le := sum_le_sum_of_subset_of_nonneg sub'
        (fun i hi _ => (oldpos i (mem_union_left T hi)).le)
      have eq := sum_erase_add D x ha
      rw [sum_union dis]
      linarith
    · have sub' : D ⊆ G := fun i hi => (mem_insert.mp (sub hi)).resolve_left
          (fun e => ha (e ▸ hi))
      obtain ⟨i, hi, h⟩ := pg D sub' ne
      exact ⟨i, hi, by linarith⟩
  · intro D sub ne
    obtain ⟨i, hi, h⟩ := pt D sub ne
    exact ⟨i, hi, by rw [sum_insert outside]; linarith⟩
  · intro hc
    refine ⟨⟨a, mem_insert_self ..⟩, ?_⟩
    by_contra ht
    have et := Finset.not_nonempty_iff_eq_empty.mp ht
    subst T
    simp only [union_empty, sum_empty] at *
    have hn : G.Nonempty := by
      by_contra h
      simp [Finset.not_nonempty_iff_eq_empty.mp h] at hc
    exact (not_lt_of_ge small) (sum_pos (fun i hi => oldpos i hi) hn)

/-- Two-bin lemma (rooted-half report, Lemma 1), including both nonempty bins
when there are at least two labels. The bound also holds with the actual total. -/
theorem rooted_half_partition (x : ι → ℝ) (S : Finset ι)
    (pos : ∀ i ∈ S, 0 < x i) :
    ∃ G T : Finset ι, Disjoint G T ∧ G ∪ T = S ∧
      (∀ B ∈ [G,T], ∀ D ⊆ B, D.Nonempty → ∃ i ∈ D, 2 * D.sum x - x i ≤ S.sum x) ∧
      (2 ≤ S.card → G.Nonempty ∧ T.Nonempty) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, ∅, by simp, by simp, by simp, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨G,T,dis,un,paid,_⟩ := ih (fun i hi => pos i (mem_insert_of_mem hi))
    have pg := paid G (by simp)
    have pt := paid T (by simp)
    rcases le_total (G.sum x) (T.sum x) with h | h
    · obtain ⟨d,u,g,t,n⟩ := put_in_smaller x ha pos dis un pg pt h
      exact ⟨_,_,d,u,by simpa [Paid] using And.intro g t,n⟩
    · obtain ⟨d,u,t,g,n⟩ := put_in_smaller x ha pos dis.symm (union_comm T G ▸ un) pt pg h
      exact ⟨_,_,d,u,by simpa [Paid] using And.intro t g,n⟩

end Erdos708
