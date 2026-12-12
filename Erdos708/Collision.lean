import Erdos708.ExactLists
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Erdos708.Deficit

namespace Erdos708
open Finset

/-- Arithmetic part of the collision bound in equation (4), with an
explicit retained density c in the two lists. The ratio is the coincidence
probability of two independent uniform draws when lists are nonempty. -/
theorem supportedList_collision_bound (s M h k : ℕ) (c : ℝ)
    (X Y : Finset ℕ) (subX : X ⊆ exactList s M h) (subY : Y ⊆ exactList s M k)
    (pm : 0 < M) (ph : 0 < h) (pk : 0 < k) (pc : 0 < c)
    (sizeh : c*((M : ℝ)/h) ≤ (X).card)
    (sizek : c*((M : ℝ)/k) ≤ (Y).card) :
    (((X ∩ Y).card : ℝ) /
      ((X).card * (Y).card)) ≤
      (((h.gcd k : ℕ) : ℝ)/M + (h : ℝ)*k/(M : ℝ)^2) / c^2 := by
  have pmr : (0 : ℝ) < M := by exact_mod_cast pm
  have phr : (0 : ℝ) < h := by exact_mod_cast ph
  have pkr : (0 : ℝ) < k := by exact_mod_cast pk
  have pl : (0 : ℝ) < h.lcm k := by
    exact_mod_cast Nat.pos_of_ne_zero (Nat.lcm_ne_zero ph.ne' pk.ne')
  have inc : X ∩ Y ⊆
      (window s M).filter (fun b => h ∣ b ∧ k ∣ b) := by
    intro b hb
    obtain ⟨hl,kl⟩ := mem_inter.mp hb
    obtain ⟨inI,hd⟩ := mem_filter.mp (subX hl)
    exact mem_filter.mpr ⟨inI,hd.1,(mem_filter.mp (subY kl)).2.1⟩
  have count := (card_le_card inc).trans (count_common_multiples s M h k ph pk)
  have countR : (((X ∩ Y).card : ℕ) : ℝ) ≤
      (M : ℝ)/h.lcm k + 1 := by
    have div : ((M / h.lcm k : ℕ) : ℝ) ≤ (M : ℝ)/h.lcm k :=
      (le_div_iff₀ pl).mpr (by exact_mod_cast Nat.div_mul_le_self M (h.lcm k))
    exact (by exact_mod_cast count : _ ≤ ((M / h.lcm k : ℕ) : ℝ)+1).trans
      (add_le_add_right div 1)
  have sh : (0 : ℝ) < (X).card :=
    (mul_pos pc (div_pos pmr phr)).trans_le sizeh
  have sk : (0 : ℝ) < (Y).card :=
    (mul_pos pc (div_pos pmr pkr)).trans_le sizek
  have den := mul_le_mul sizeh sizek (mul_nonneg pc.le (div_nonneg pmr.le pkr.le)) sh.le
  have gcd : (h.gcd k : ℝ) * (h.lcm k : ℝ) = (h : ℝ)*k := by
    exact_mod_cast Nat.gcd_mul_lcm h k
  calc
    _ ≤ ((M : ℝ)/h.lcm k+1) / ((c*((M : ℝ)/h))*(c*((M : ℝ)/k))) :=
      div_le_div₀ (by positivity) countR (by positivity) den
    _ = (((M : ℝ)/h.lcm k+1)*((h : ℝ)*k)) / (c^2*(M : ℝ)^2) := by
      field_simp [ne_of_gt pl, ne_of_gt pmr, ne_of_gt phr, ne_of_gt pkr, ne_of_gt pc, Nat.lcm_ne_zero ph.ne' pk.ne']
      ring
    _ = _ := by
      rw [← gcd]
      field_simp [ne_of_gt pl, ne_of_gt pmr, ne_of_gt phr, ne_of_gt pkr, ne_of_gt pc, Nat.lcm_ne_zero ph.ne' pk.ne']
      ring

/-- Collision bound for the full exact lists. -/
theorem exactList_collision_bound (s M h k : ℕ) (c : ℝ)
    (pm : 0 < M) (ph : 0 < h) (pk : 0 < k) (pc : 0 < c)
    (sizeh : c*((M : ℝ)/h) ≤ (exactList s M h).card)
    (sizek : c*((M : ℝ)/k) ≤ (exactList s M k).card) :
    (((exactList s M h ∩ exactList s M k).card : ℝ) /
      ((exactList s M h).card * (exactList s M k).card)) ≤
      (((h.gcd k : ℕ) : ℝ)/M + (h : ℝ)*k/(M : ℝ)^2) / c^2 :=
  supportedList_collision_bound s M h k c _ _ Subset.rfl Subset.rfl pm ph pk pc sizeh sizek

/-- Removing both endpoints costs at most two labels per counted pair.
The pair set may contain both orientations without affecting validity. -/
theorem prune_conflict_pairs {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (pairs : Finset (ι × ι)) :
    ∃ T ⊆ S, S.card ≤ T.card + 2*pairs.card ∧
      ∀ e ∈ pairs, e.1 ∉ T ∧ e.2 ∉ T := by
  let R := pairs.biUnion (fun e => ({e.1,e.2} : Finset ι))
  refine ⟨S \ R, sdiff_subset,?_,?_⟩
  · have size : R.card ≤ pairs.card*2 := by
      apply card_biUnion_le_card_mul
      intro e _
      exact (card_insert_le _ _).trans (by simp)
    have recover : (S \ R) ∪ R = S ∪ R := sdiff_union_self_eq_union
    have le : S.card ≤ ((S \ R) ∪ R).card := card_le_card (by rw [recover]; exact subset_union_left)
    have bound := le.trans (card_union_le (S \ R) R)
    omega
  · intro e he
    constructor <;> intro hi
    · exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨e,he,by simp⟩)
    · exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨e,he,by simp⟩)

/-- If every source prime-power demand has an owning slot, assign the
placed slots to their points and pay the remaining deficits by the
number of prime bases of the omitted slots. -/
theorem H_le_slot_repair {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (s M : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (S K : Finset ι) (row label point : ι → ℕ)
    (owns : ∀ a ∈ A, ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → p^j ∣ a →
      ∃ i ∈ S, row i = a ∧ p^j ∣ label i)
    (place : ∀ i ∈ K, point i ∈ window s M ∧ label i ∣ point i)
    (labelpos : ∀ i ∈ S, 0 < label i)
    (conflictFree : ∀ p : ℕ, p.Prime → Set.InjOn point
      (↑(K.filter (fun i => p ∣ label i)) : Set ι)) :
    H M A (window s M) ≤ K.card + ∑ i ∈ S \ K, (label i).primeFactors.card := by
  classical
  let F := K.image point
  let R := S \ K
  have inside : F ⊆ window s M := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact (place i hi).1
  have budget (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : 0 < j) :
      countLevel A (p^j) ≤ countLevel F (p^j) + (R.filter (fun i => p ∣ label i)).card := by
    let L := K.filter (fun i => p^j ∣ label i)
    let T := R.filter (fun i => p ∣ label i)
    have owner (a : {a // a ∈ A.filter (p^j ∣ ·)}) :
        ∃ i ∈ (L ∪ T), row i = a.val := by
      obtain ⟨mem,div⟩ := mem_filter.mp a.property
      obtain ⟨i,hi,eq,d⟩ := owns a.val mem p hp j hj div
      refine ⟨i,mem_union.mpr ?_,eq⟩
      by_cases kept : i ∈ K
      · exact Or.inl (mem_filter.mpr ⟨kept,d⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,kept⟩,
          (dvd_pow_self p hj.ne').trans d⟩)
    have leL : L.card ≤ countLevel F (p^j) := by
      apply card_le_card_of_injOn point
      · intro i hi
        obtain ⟨ik,d⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨mem_image.mpr ⟨i,ik,rfl⟩, d.trans (place i ik).2⟩
      · apply (conflictFree p hp).mono
        intro i hi
        obtain ⟨ik,d⟩ := mem_filter.mp hi
        exact mem_filter.mpr ⟨ik,(dvd_pow_self p hj.ne').trans d⟩
    choose f fmem feq using owner
    have routed : countLevel A (p^j) ≤ (L ∪ T).card := by
      have h := card_le_card_of_injOn (s := (A.filter (p^j ∣ ·)).attach) f
        (fun a _ => fmem a) (fun a _ b _ eq =>
          Subtype.ext ((feq a).symm.trans ((congrArg row eq).trans (feq b))))
      simpa only [card_attach] using h
    exact routed.trans ((card_union_le _ _).trans (Nat.add_le_add_right leL _))
  have cost : (∑ p ∈ primesTo M,
       (exponentsTo M p).sup (fun j => countLevel A (p^j)-countLevel F (p^j))) ≤
       ∑ i ∈ R, (label i).primeFactors.card := by
    refine (sum_le_sum (g := fun p => (R.filter (fun i => p ∣ label i)).card) ?_).trans ?_
    · intro p hp
      apply Finset.sup_le
      intro j hj
      have := budget p (mem_filter.mp hp).2 j (mem_Icc.mp (mem_filter.mp hj).1).1
      change _ ≤ (R.filter (fun i => p ∣ label i)).card
      omega
    · simp only [card_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro i hi
      rw [← card_filter]
      apply card_le_card
      intro p hp
      exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2,
        (mem_filter.mp hp).2, (labelpos i (mem_sdiff.mp hi).1).ne'⟩
  rw [H_deficit_formula A M s bounds]
  apply le_trans (b := F.card + ∑ p ∈ primesTo M,
    (exponentsTo M p).sup (fun j => countLevel A (p^j)-countLevel F (p^j)))
  · exact Nat.sInf_le ⟨F,inside,rfl⟩
  · exact Nat.add_le_add card_image_le cost

end Erdos708
