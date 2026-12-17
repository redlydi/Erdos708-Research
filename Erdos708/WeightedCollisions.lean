import Erdos708.SlotConstruction
import Erdos708.FirstMoment

namespace Erdos708
open Finset

/-- Only omitted mixed slots incur a charge above the original two
slots per row. The excess is bounded by the maximum prime support. -/
theorem H_le_two_mul_add_omitted_mixed {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (s r : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (K : Finset (ℕ × Bool)) (point : ℕ × Bool → ℕ)
    (sub : K ⊆ A ×ˢ (univ : Finset Bool)) :
    let S := A ×ˢ (univ : Finset Bool)
    let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
    (∀ i ∈ K, point i ∈ window s M ∧ label i ∣ point i) →
    (∀ p : ℕ, p.Prime → Set.InjOn point
      (↑(K.filter (fun i => p ∣ label i)) : Set (ℕ × Bool))) →
    (∀ i ∈ S, (label i).primeFactors.card ≤ r) →
    H M A (window s M) ≤
      2*A.card + ((S \ K).filter (fun i => 2 ≤ (label i).primeFactors.card)).card*r := by
  dsimp only
  intro place free rank
  let S := A ×ˢ (univ : Finset Bool)
  let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
  let B := (S \ K).filter (fun i => 2 ≤ (label i).primeFactors.card)
  have pos (i : ℕ × Bool) (hi : i ∈ S) : 0 < label i := by
    have ha := (mem_product.mp hi).1
    have p : 0 < slots.left i.1 * slots.right i.1 :=
      (slots.product i.1 ha).symm ▸ (bounds i.1 ha).1
    cases flag : i.2
    · simpa [label,flag] using Nat.pos_of_mul_pos_left p
    · simpa [label,flag] using Nat.pos_of_mul_pos_right p
  have base := H_le_slot_repair A s M bounds S K Prod.fst label point
    (fun a ha p hp j hj hd => extracted_slots_own_levels slots bounds a ha p j hp hj hd) place pos free
  have charge : (∑ i ∈ S \ K, (label i).primeFactors.card) ≤ (S \ K).card + B.card*r := by
    have pointwise (i : ℕ × Bool) (hi : i ∈ S \ K) :
        (label i).primeFactors.card ≤ 1 + (if 2 ≤ (label i).primeFactors.card then r else 0) := by
      split
      · exact (rank i (mem_sdiff.mp hi).1).trans (Nat.le_add_left _ _)
      · omega
    calc
      _ ≤ ∑ i ∈ S \ K, (1 + if 2 ≤ (label i).primeFactors.card then r else 0) :=
        sum_le_sum pointwise
      _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [B]
  have size : (S \ K).card + K.card = 2*A.card := by
    rw [card_sdiff_add_card_eq_card sub]
    simp [S, Nat.mul_comm]
  change H M A (window s M) ≤ 2*A.card + B.card*r
  omega

/-- For any assignment to the retained slots, remove the endpoints of
the counted conflicts and apply the deterministic repair bound. -/
theorem H_le_assignment_cost {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (s r : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (U : Finset (ℕ × Bool)) (point : ℕ × Bool → ℕ)
    (sub : U ⊆ A ×ˢ (univ : Finset Bool)) :
    let S := A ×ˢ (univ : Finset Bool)
    let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
    let bad := (U ×ˢ U).filter (fun ij =>
      ij.1 ≠ ij.2 ∧ point ij.1 = point ij.2 ∧ 1 < (label ij.1).gcd (label ij.2))
    (∀ i ∈ U, point i ∈ window s M ∧ label i ∣ point i) →
    (∀ i ∈ S, (label i).primeFactors.card ≤ r) →
    H M A (window s M) ≤
      2*A.card + (((S \ U).filter (fun i => 2 ≤ (label i).primeFactors.card)).card +
        2*bad.card)*r := by
  dsimp only
  intro place rank
  let S := A ×ˢ (univ : Finset Bool)
  let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
  let bad := (U ×ˢ U).filter (fun ij =>
    ij.1 ≠ ij.2 ∧ point ij.1 = point ij.2 ∧ 1 < (label ij.1).gcd (label ij.2))
  obtain ⟨K,ku,lost,pruned⟩ := prune_conflict_pairs U bad
  have free (p : ℕ) (hp : p.Prime) : Set.InjOn point
      (↑(K.filter (fun i => p ∣ label i)) : Set (ℕ × Bool)) := by
    intro i hi j hj eq
    by_contra ne
    obtain ⟨ik,ip⟩ := mem_filter.mp hi
    obtain ⟨jk,jp⟩ := mem_filter.mp hj
    have ap := (bounds i.1 (mem_product.mp (sub (ku ik))).1).1
    have mul := slots.product i.1 (mem_product.mp (sub (ku ik))).1
    have pp : 0 < slots.left i.1 * slots.right i.1 := mul.symm ▸ ap
    have lp : 0 < label i := by
      cases flag : i.2
      · simpa [label,flag] using Nat.pos_of_mul_pos_left pp
      · simpa [label,flag] using Nat.pos_of_mul_pos_right pp
    have gcd := hp.one_lt.trans_le (Nat.le_of_dvd
      (Nat.gcd_pos_of_pos_left _ lp) (Nat.dvd_gcd ip jp))
    have pair : (i,j) ∈ bad :=
      mem_filter.mpr ⟨mem_product.mpr ⟨ku ik,ku jk⟩,ne,eq,gcd⟩
    exact (pruned (i,j) pair).1 ik
  have base := H_le_two_mul_add_omitted_mixed slots s r bounds K point (ku.trans sub)
    (fun i hi => place i (ku hi)) free rank
  let mixed := fun i => 2 ≤ (label i).primeFactors.card
  have extra : (U \ K).card ≤ 2*bad.card := by
    have count := card_sdiff_add_card_eq_card ku
    omega
  have subset : (S \ K).filter mixed ⊆ ((S \ U).filter mixed) ∪ (U \ K) := by
    intro i hi
    obtain ⟨hsk,hm⟩ := mem_filter.mp hi
    obtain ⟨hs,hk⟩ := mem_sdiff.mp hsk
    by_cases iu : i ∈ U
    · exact mem_union_right _ (mem_sdiff.mpr ⟨iu,hk⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hs,iu⟩,hm⟩)
  have size := (card_le_card subset).trans ((card_union_le _ _).trans (Nat.add_le_add_left extra _))
  exact base.trans (Nat.add_le_add_left (Nat.mul_le_mul_right r size) _)

/-- First moment plus repair gives a finite bound from any finite
distribution of valid assignments with the stated total collision mass. -/
theorem H_le_expected_assignment_cost {A : Finset ℕ} {M W : ℕ} {Ω : Type*}
    (slots : ExtractedSlots A M W) (s r : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (U : Finset (ℕ × Bool)) (point : Ω → ℕ × Bool → ℕ)
    (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (outcomes : Finset Ω) (ne : outcomes.Nonempty) (weights : Ω → ℝ)
    (wpos : ∀ f ∈ outcomes, 0 ≤ weights f) (mass : ∑ f ∈ outcomes, weights f = 1)
    (E : ℝ) :
    let S := A ×ˢ (univ : Finset Bool)
    let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
    let bad := fun f (ij : (ℕ × Bool) × (ℕ × Bool)) =>
      ij.1 ≠ ij.2 ∧ point f ij.1 = point f ij.2 ∧ 1 < (label ij.1).gcd (label ij.2)
    (∀ f ∈ outcomes, ∀ i ∈ U, point f i ∈ window s M ∧ label i ∣ point f i) →
    (∀ i ∈ S, (label i).primeFactors.card ≤ r) →
    (∑ ij ∈ U ×ˢ U, ∑ f ∈ outcomes, if bad f ij then weights f else 0) ≤ E →
    (H M A (window s M) : ℝ) ≤
      2*A.card + ((((S \ U).filter (fun i => 2 ≤ (label i).primeFactors.card)).card : ℝ)
        + 2*E)*r := by
  dsimp only
  intro place rank budget
  let label := fun i : ℕ × Bool => if i.2 then slots.left i.1 else slots.right i.1
  let bad := fun f (ij : (ℕ × Bool) × (ℕ × Bool)) =>
    ij.1 ≠ ij.2 ∧ point f ij.1 = point f ij.2 ∧ 1 < (label ij.1).gcd (label ij.2)
  letI : DecidableRel bad := fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  obtain ⟨f,hf,small⟩ := exists_le_average_conflicts outcomes ne (U ×ˢ U) bad weights wpos mass
  have pairBound := small.trans budget
  have finite := H_le_assignment_cost slots s r bounds U (point f) sub (place f hf) rank
  push_cast at finite ⊢
  exact (by exact_mod_cast finite : (H M A (window s M) : ℝ) ≤ _).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_left pairBound (by norm_num)) _)
      (Nat.cast_nonneg _)) _)

/-- Summing the arithmetic collision bound over a finite set of pairs
uses only the total gcd budget and the largest numerical label. -/
theorem sum_collision_ratios_le {ι : Type*} (P : Finset ι) (h k : ι → ℕ)
    (s M L : ℕ) (c G : ℝ) (pm : 0 < M) (pc : 0 < c)
    (bound : ∀ i ∈ P, 0 < h i ∧ 0 < k i ∧ h i ≤ L ∧ k i ≤ L)
    (sizes : ∀ i ∈ P,
      c*((M : ℝ)/h i) ≤ (exactList s M (h i)).card ∧
      c*((M : ℝ)/k i) ≤ (exactList s M (k i)).card)
    (gcdBudget : (∑ i ∈ P, ((h i).gcd (k i) : ℝ)) ≤ G) :
    (∑ i ∈ P, (((exactList s M (h i) ∩ exactList s M (k i)).card : ℝ) /
      ((exactList s M (h i)).card * (exactList s M (k i)).card))) ≤
      (G/M + P.card*((L : ℝ)^2/(M : ℝ)^2))/c^2 := by
  have pmr : 0 < (M : ℝ) := by exact_mod_cast pm
  have globalPair (i : ι) (hi : i ∈ P) :
      (((exactList s M (h i) ∩ exactList s M (k i)).card : ℝ) /
      ((exactList s M (h i)).card * (exactList s M (k i)).card)) ≤
      ((((h i).gcd (k i) : ℝ)/M + (L : ℝ)^2/(M : ℝ)^2) / c^2) := by
    obtain ⟨ph,pk,hl,kl⟩ := bound i hi
    have le : (h i : ℝ)*k i ≤ (L : ℝ)^2 := by
      rw [pow_two]
      exact mul_le_mul (by exact_mod_cast hl) (by exact_mod_cast kl) (by positivity) (by positivity)
    exact (exactList_collision_bound s M (h i) (k i) c pm ph pk pc (sizes i hi).1
      (sizes i hi).2).trans (div_le_div_of_nonneg_right
        (add_le_add_left (div_le_div_of_nonneg_right le (by positivity)) _) (by positivity))
  calc
    _ ≤ ∑ i ∈ P, ((((h i).gcd (k i) : ℝ)/M + (L : ℝ)^2/(M : ℝ)^2) / c^2) :=
      sum_le_sum globalPair
    _ = ((∑ i ∈ P, ((h i).gcd (k i) : ℝ))/M +
      P.card*((L : ℝ)^2/(M : ℝ)^2))/c^2 := by
      simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ _ := div_le_div_of_nonneg_right
      (add_le_add_right (div_le_div_of_nonneg_right gcdBudget pmr.le) _) (by positivity)

end Erdos708
