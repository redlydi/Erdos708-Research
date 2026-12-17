import Erdos708.Atoms
import Erdos708.Problem

namespace Erdos708
open Finset
variable {ι β : Type*} [DecidableEq ι] [DecidableEq β] [Inhabited β]

/-- A list of candidate sets each of size at least the number of labels admits
a distinct choice for each label, even with arbitrary overlap. -/
theorem greedy_placement (S : Finset ι) (V : ι → Finset β)
    (capacity : ∀ i ∈ S, S.card ≤ (V i).card) :
    ∃ f : ι → β, Set.InjOn f (↑S) ∧ ∀ i ∈ S, f i ∈ V i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => default, by simp [Set.InjOn], by simp⟩
  | @insert a S fresh ih =>
    have card := card_insert_of_not_mem fresh
    obtain ⟨f,inj,mem⟩ := ih (fun i hi =>
      (by omega : S.card ≤ (insert a S).card).trans (capacity i (mem_insert_of_mem hi)))
    have strict : (S.image f).card < (V a).card := by
      have := capacity a (mem_insert_self ..)
      rw [card_image_of_injOn inj]
      omega
    obtain ⟨b,bV,bfresh⟩ := exists_mem_not_mem_of_card_lt_card strict
    refine ⟨fun i => if i = a then b else f i, ?_, ?_⟩
    · intro i hi j hj eq
      by_cases ia : i = a <;> by_cases ja : j = a
      · exact ia.trans ja.symm
      · have hjS := (mem_insert.mp hj).resolve_left ja
        have same : f j = b := by simpa [ia, ja] using eq.symm
        exact (bfresh (mem_image.mpr ⟨j,hjS,same⟩)).elim
      · have hiS := (mem_insert.mp hi).resolve_left ia
        have same : f i = b := by simpa [ia, ja] using eq
        exact (bfresh (mem_image.mpr ⟨i,hiS,same⟩)).elim
      · exact inj ((mem_insert.mp hi).resolve_left ia) ((mem_insert.mp hj).resolve_left ja)
          (by simpa [ia, ja] using eq)
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa using bV
      · simpa [show i ≠ a from fun e => fresh (e ▸ hi)] using mem i hi

/-- Uniform interval capacity. The source labels 1 through k are sent to
successive multiples strictly after s. -/
theorem interval_multiple_capacity (s M h k : ℕ) (pos : 0 < h) (bound : k*h ≤ M) :
    k ≤ countLevel (window s M) h := by
  have card : (Icc 1 k).card = k := by simp
  rw [← card]
  change ((Icc 1 k).card) ≤ ((window s M).filter (h ∣ ·)).card
  apply card_le_card_of_injOn (fun i => (s/h+i)*h)
  · intro i hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    have rem := Nat.mod_lt s pos
    have decomp := Nat.mod_add_div s h
    rw [Nat.mul_comm h] at decomp
    have l := Nat.mul_le_mul_right h lo
    have r := Nat.mul_le_mul_right h up
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ?_,dvd_mul_left _ _⟩
    rw [Nat.add_mul]
    simp only [Nat.one_mul] at l
    omega
  · intro i _ j _ eq
    exact Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_right pos eq)

/-- For M ≥ k³ every positive mixed block h with h³ ≤ M² has
at least k distinct multiples in any window of length M. -/
theorem mixed_block_capacity (s M h k : ℕ) (pos : 0 < h)
    (large : k^3 ≤ M) (mix : h^3 ≤ M^2) :
    k ≤ countLevel (window s M) h := by
  apply interval_multiple_capacity s M h k pos
  apply (Nat.pow_le_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp
  rw [mul_pow]
  calc k^3*h^3 ≤ M*M^2 := Nat.mul_le_mul large mix
       _ = M^3 := by simp [pow_succ, Nat.mul_assoc]

end Erdos708
