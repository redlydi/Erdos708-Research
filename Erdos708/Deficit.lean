import Erdos708.Repair
import Erdos708.Problem
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Lattice

namespace Erdos708
open Finset
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

def level (v : α → ℕ) (S : Finset α) (j : ℕ) := (S.filter (fun x => j ≤ v x)).card

def meets (P : Finset β) (J : β → Finset ℕ) (v : β → α → ℕ)
    (need : β → ℕ → ℕ) (S : Finset α) :=
  ∀ p ∈ P, ∀ j ∈ J p, need p j ≤ level (v p) S j

def deficit (J : β → Finset ℕ) (v : β → α → ℕ) (need : β → ℕ → ℕ)
    (F : Finset α) (p : β) := (J p).sup (fun j => need p j - level (v p) F j)

/-- The repair identity in the large-M report, §1, for an arbitrary finite
family of nested thresholds. Prime powers use v p x = x.factorization p. -/
theorem minimum_deficit_formula (I : Finset α) (P : Finset β) (J : β → Finset ℕ)
    (v : β → α → ℕ) (need : β → ℕ → ℕ) (enough : meets P J v need I) :
    sInf {k : ℕ | ∃ B ⊆ I, meets P J v need B ∧ B.card = k} =
    sInf {k : ℕ | ∃ F ⊆ I, F.card + ∑ p ∈ P, deficit J v need F p = k} := by
  classical
  apply le_antisymm
  · have ne : Set.Nonempty {k : ℕ | ∃ F ⊆ I, F.card + ∑ p ∈ P, deficit J v need F p = k} :=
      ⟨_, I, Finset.Subset.rfl, rfl⟩
    obtain ⟨F, sub, cost⟩ := Nat.sInf_mem ne
    choose T tsub tc tl using fun p => nested_repair (v p) (deficit J v need F p) (I \ F)
    let B := F ∪ P.biUnion T
    have bs : B ⊆ I := union_subset sub (biUnion_subset.mpr fun p _ =>
      (tsub p).trans sdiff_subset)
    have cover : meets P J v need B := by
      intro p hp j hj
      let L := fun (S : Finset α) => S.filter (fun x => j ≤ v p x)
      have unionCount (S : Finset α) (dis : Disjoint F S) :
          (L (F ∪ S)).card = (L F).card + (L S).card := by
        dsimp [L]
        rw [filter_union, card_union_of_disjoint]
        exact dis.mono (filter_subset _ _) (filter_subset _ _)
      have all := enough p hp j hj
      change need p j ≤ (L I).card at all
      have decomp := unionCount (I \ F) disjoint_sdiff
      rw [union_sdiff_of_subset sub] at decomp
      have d := Finset.le_sup (f := fun j => need p j - level (v p) F j) hj
      change need p j - (L F).card ≤ deficit J v need F p at d
      have best := tl p j
      change (L (T p)).card = min _ (L (I \ F)).card at best
      have part : F ∪ T p ⊆ B := union_subset_union_right (subset_biUnion_of_mem T hp)
      refine le_trans ?_ (card_le_card (filter_subset_filter _ part))
      rw [unionCount (T p) (disjoint_sdiff.mono_right (tsub p))]
      omega
    have lb := Nat.sInf_le (s := {k : ℕ | ∃ B ⊆ I, meets P J v need B ∧ B.card = k})
      (show B.card ∈ _ from ⟨B, bs, cover, rfl⟩)
    rw [← cost]
    exact lb.trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le.trans (sum_le_sum fun p _ => tc p)) _))
  · have ne : Set.Nonempty {k : ℕ | ∃ B ⊆ I, meets P J v need B ∧ B.card = k} :=
      ⟨_, I, Finset.Subset.rfl, enough, rfl⟩
    obtain ⟨B, sub, cov, card⟩ := Nat.sInf_mem ne
    apply Nat.sInf_le
    refine ⟨B, sub, ?_⟩
    rw [← card]
    have zero : ∀ p ∈ P, deficit J v need B p = 0 := by
      intro p hp
      apply Nat.eq_zero_of_le_zero
      exact Finset.sup_le fun j hj => Nat.sub_eq_zero_of_le (cov p hp j hj) |>.le
    simp [Finset.sum_eq_zero zero]

def primesTo (M : ℕ) := (range (M+1)).filter Nat.Prime
def exponentsTo (M p : ℕ) := (Icc 1 M).filter (fun j => p ^ j ≤ M)

theorem valuation_level {S : Finset ℕ} (pos : ∀ x ∈ S, x ≠ 0)
    {p : ℕ} (hp : p.Prime) (j : ℕ) :
    level (fun x : ℕ => x.factorization p) S j = countLevel S (p ^ j) := by
  unfold level countLevel
  congr 1
  apply filter_congr
  intro x hx
  exact (hp.pow_dvd_iff_le_factorization (pos x hx)).symm

/-- Exact optimization identity from §1, uniformly over A and the shift s. -/
theorem H_deficit_formula (A : Finset ℕ) (M s : ℕ)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    H M A (window s M) =
      sInf {k : ℕ | ∃ F ⊆ window s M, F.card + ∑ p ∈ primesTo M,
        (exponentsTo M p).sup (fun j => countLevel A (p^j) - countLevel F (p^j)) = k} := by
  let I := window s M
  let P := primesTo M
  let J := exponentsTo M
  let v := fun (p x : ℕ) => x.factorization p
  let need := fun (p j : ℕ) => countLevel A (p ^ j)
  have nz (B : Finset ℕ) (sub : B ⊆ I) : ∀ x ∈ B, x ≠ 0 := by
    intro x hx
    have := (mem_Ioc.mp (sub hx)).1
    omega
  have equiv (B : Finset ℕ) (sub : B ⊆ I) : meets P J v need B ↔ Covers M A B := by
    constructor
    · intro h p hp j hj small
      have pm : p ≤ M := (Nat.le_pow hj).trans small
      have jm : j ≤ M := (Nat.lt_pow_self hp.one_lt).le.trans small
      have h' := h p (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩) j
        (mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,jm⟩,small⟩)
      simpa only [v, need, valuation_level (nz B sub) hp] using h'
    · intro h p hp j hj
      obtain ⟨_,prime⟩ := mem_filter.mp hp
      obtain ⟨rangeJ,small⟩ := mem_filter.mp hj
      exact (valuation_level (nz B sub) prime j).symm ▸ h p prime j (mem_Icc.mp rangeJ).1 small
  have top := (equiv I Finset.Subset.rfl).mpr (whole_window_covers s ha)
  have entry (F : Finset ℕ) (sub : F ⊆ I) :
      (∑ p ∈ P, deficit J v need F p) = ∑ p ∈ primesTo M,
        (exponentsTo M p).sup (fun j => countLevel A (p^j) - countLevel F (p^j)) := by
    apply sum_congr rfl
    intro p hp
    simp only [deficit, v, J, need, valuation_level (nz F sub) (mem_filter.mp hp).2]
  calc
    H M A I = sInf {k : ℕ | ∃ B ⊆ I, meets P J v need B ∧ B.card = k} := by
      apply congrArg sInf
      ext k
      constructor
      · rintro ⟨B, sub, h, rfl⟩
        exact ⟨B, sub, (equiv B sub).mpr h, rfl⟩
      · rintro ⟨B, sub, h, rfl⟩
        exact ⟨B, sub, (equiv B sub).mp h, rfl⟩
    _ = _ := (minimum_deficit_formula I P J v need top).trans (by
      apply congrArg sInf
      ext k
      constructor
      · rintro ⟨F, sub, rfl⟩
        exact ⟨F, sub, by rw [entry F sub]⟩
      · rintro ⟨F, sub, rfl⟩
        exact ⟨F, sub, by rw [entry F sub]⟩)

/-- Interval transport, §2, Lemma 1. This bound applies to each initial
choice F individually, including the empty set and the whole window. -/
theorem tau_le_deficit_cost {A F : Finset ℕ} (M s : ℕ)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) (sub : F ⊆ window s M) :
    tau A (window s M) ≤ F.card + ∑ p ∈ primesTo M,
        (exponentsTo M p).sup (fun j => countLevel A (p^j) - countLevel F (p^j)) := by
  apply (tau_le_H s ha).trans
  rw [H_deficit_formula A M s ha]
  exact Nat.sInf_le ⟨F, sub, rfl⟩

end Erdos708
