import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos708
open Finset

/-- The method obstruction in §1 for arbitrary choices of a pair from each
quadruple. The cores through the witness vertex form a clique. -/
theorem four_prime_core_clique (P : Finset ℕ) (large : 4 ≤ P.card)
    (pair : Finset ℕ → Finset ℕ)
    (choosePair : ∀ Q ∈ P.powersetCard 4, pair Q ⊆ Q ∧ (pair Q).card = 2) :
    let H := (P.powersetCard 4).image pair
    P.card * (P.card - 1) ≤ 12 * H.card ∧
    ∃ p ∈ P, P.card - 1 ≤ 6 * (H.filter (fun e => p ∈ e)).card := by
  classical
  let F := P.powersetCard 4
  let H := F.image pair
  have edge (e : Finset ℕ) (he : e ∈ H) : e ⊆ P ∧ e.card = 2 := by
    obtain ⟨Q,hQ,rfl⟩ := mem_image.mp he
    exact ⟨(choosePair Q hQ).1.trans (mem_powersetCard.mp hQ).1,(choosePair Q hQ).2⟩
  have fibre (e : Finset ℕ) (he : e ∈ H) :
      (F.filter (fun Q => pair Q = e)).card ≤ (P.card-2).choose 2 := by
    have sub (Q : Finset ℕ) (hQ : Q ∈ F.filter (fun Q => pair Q = e)) : e ⊆ Q := by
      rw [← (mem_filter.mp hQ).2]
      exact (choosePair Q (mem_filter.mp hQ).1).1
    calc
      _ ≤ ((P \ e).powersetCard 2).card := by
        apply card_le_card_of_injOn (fun Q => Q \ e)
        · intro Q hQ
          obtain ⟨qp,qc⟩ := mem_powersetCard.mp (mem_filter.mp hQ).1
          apply mem_powersetCard.mpr
          refine ⟨fun x hx => mem_sdiff.mpr ⟨qp (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,?_⟩
          rw [card_sdiff (sub Q hQ),qc,(edge e he).2]
        · intro Q hQ R hR eq
          exact (sdiff_union_of_subset (sub Q hQ)).symm.trans
            ((congrArg (fun X : Finset ℕ => X ∪ e) eq).trans (sdiff_union_of_subset (sub R hR)))
      _ = _ := by rw [card_powersetCard,card_sdiff (edge e he).1,(edge e he).2]
  have cover : P.card.choose 4 ≤ H.card * (P.card-2).choose 2 := by
    calc
      _ = F.card := (card_powersetCard _ _).symm
      _ = ∑ e ∈ H, (F.filter (fun Q => pair Q = e)).card := card_eq_sum_card_image pair F
      _ ≤ ∑ _e ∈ H, (P.card-2).choose 2 := sum_le_sum fibre
      _ = _ := by simp
  have twice : P.card.choose 2 * 2 = P.card * (P.card - 1) := by
    simpa using Nat.choose_succ_right_eq P.card 1
  have edges : P.card * (P.card-1) ≤ 12 * H.card := by
    have pos := Nat.choose_pos (show 2 ≤ P.card-2 by omega)
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [← twice]
    have h : P.card.choose 4 * 6 = P.card.choose 2 * (P.card-2).choose 2 :=
      Nat.choose_mul large (show 2 ≤ 4 by decide)
    calc
      _ = (P.card.choose 4 * 6)*2 := by rw [h]; ac_rfl
      _ ≤ (H.card * (P.card-2).choose 2 * 6)*2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cover)
      _ = _ := by rw [show (12:ℕ) = 6*2 by decide]; ac_rfl
  let deg := fun p => (H.filter (fun e => p ∈ e)).card
  obtain ⟨p,hp,top⟩ := exists_max_image P deg (card_pos.mp (by omega))
  have inc : 2 * H.card ≤ P.card * deg p := by
    calc
      _ = ∑ _e ∈ H, 2 := by simp [Nat.mul_comm]
      _ = ∑ e ∈ H, ∑ x ∈ P, if x ∈ e then 1 else 0 := by
        apply sum_congr rfl
        intro e he
        rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (edge e he).1]
        simp [(edge e he).2]
      _ = ∑ x ∈ P, deg x := by rw [sum_comm]; simp [deg]
      _ ≤ ∑ _x ∈ P, deg p := sum_le_sum top
      _ = _ := by simp
  refine ⟨edges,p,hp,?_⟩
  change P.card - 1 ≤ 6 * deg p
  apply Nat.le_of_mul_le_mul_left _ (show 0 < P.card by omega)
  calc
    _ ≤ 12 * H.card := edges
    _ = 6 * (2 * H.card) := by rw [← Nat.mul_assoc]
    _ ≤ 6 * (P.card * deg p) := Nat.mul_le_mul_left _ inc
    _ = _ := Nat.mul_left_comm _ _ _

end Erdos708
