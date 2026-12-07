import Erdos708.Deficit
import Erdos708.Placement

namespace Erdos708
open Finset

/-- The finite cubic regime of the prime-power covering theorem.
The reserved source row accounts for one slot, and each other row for two. -/
theorem H_le_two_sub_one_of_cube (A : Finset ℕ) (M s : ℕ) (ne : A.Nonempty)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (large : (2*A.card-1)^3 ≤ M) :
    H M A (window s M) ≤ 2*A.card-1 := by
  classical
  obtain ⟨a₀, ha₀⟩ := ne
  let I := window s M
  let k := 2*A.card-1
  obtain ⟨apos, am⟩ := bounds a₀ ha₀
  obtain ⟨b₀, hb₀⟩ := card_pos.mp
    (interval_multiple_capacity s M a₀ 1 apos (by simpa using am))
  have bI : b₀ ∈ I := (mem_filter.mp hb₀).1
  have bdiv : a₀ ∣ b₀ := (mem_filter.mp hb₀).2
  have split (a : ℕ) : ∃ G T : Finset ℕ,
      a ∈ A → (Disjoint G T ∧ G ∪ T = a.primeFactors ∧
        ∀ C ∈ [G,T], 2 ≤ C.card →
          (C.prod (fun p => p^a.factorization p))^3 ≤ a^2) := by
    by_cases ha : a ∈ A
    · obtain ⟨G,T,dis,un,_,h⟩ := prime_power_atom_split a (bounds a ha).1
      exact ⟨G,T,fun _ => ⟨dis,un,fun C hc => (h C hc).2⟩⟩
    · exact ⟨∅,∅,fun h => (ha h).elim⟩
  choose G T parts using split
  let S := (A.erase a₀) ×ˢ (univ : Finset Bool)
  let C := fun i : ℕ × Bool => if i.2 then G i.1 else T i.1
  let h := fun i : ℕ × Bool => (C i).prod (fun p => p^i.1.factorization p)
  let L := S.filter (fun i => 2 ≤ (C i).card)
  let R := S.filter (fun i => (C i).card = 1)
  have size : S.card + 1 = k := by
    have := card_pos.mpr (show A.Nonempty from ⟨a₀,ha₀⟩)
    simp [S, card_erase_of_mem ha₀, k]
    omega
  have source (i : ℕ × Bool) (hi : i ∈ S) : i.1 ∈ A :=
    mem_of_mem_erase (mem_product.mp hi).1
  have belongs (i : ℕ × Bool) (hi : i ∈ S) : C i ∈ [G i.1,T i.1] := by
    by_cases e : i.2 = true <;> simp [C,e]
  let V := fun i => (I.filter (h i ∣ ·)).erase b₀
  have capacity (i : ℕ × Bool) (hi : i ∈ L) : L.card ≤ (V i).card := by
    obtain ⟨hs,hc⟩ := mem_filter.mp hi
    have a := bounds i.1 (source i hs)
    have mix := (parts i.1 (source i hs)).2.2 (C i) (belongs i hs) hc
    have pos : 0 < h i := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p hp => by
      have pf : p ∈ i.1.primeFactors := by
        rw [← (parts i.1 (source i hs)).2.1]
        cases e : i.2 <;> simp_all [C]
      exact (pow_pos (Nat.prime_of_mem_primeFactors pf).pos _).ne')
    have avail := mixed_block_capacity s M (h i) k pos large
      (mix.trans (Nat.pow_le_pow_left a.2 2))
    have less : L.card ≤ S.card := card_le_card (filter_subset _ _)
    have drop : (I.filter (h i ∣ ·)).card ≤ ((I.filter (h i ∣ ·)).erase b₀).card + 1 := by
      by_cases existsB : b₀ ∈ I.filter (h i ∣ ·)
      · rw [card_erase_of_mem existsB]; omega
      · simp [erase_eq_of_not_mem existsB]
    change k ≤ (I.filter (h i ∣ ·)).card at avail
    change _ ≤ ((I.filter (h i ∣ ·)).erase b₀).card
    omega
  obtain ⟨f,inj,placed⟩ := greedy_placement L V capacity
  let F := insert b₀ (L.image f)
  have sub : F ⊆ I := by
    apply insert_subset bI
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact (mem_filter.mp (mem_of_mem_erase (placed i hi))).1
  have cardF : F.card = L.card+1 := by
    have fresh : b₀ ∉ L.image f := by
      rintro hb
      obtain ⟨i,hi,e⟩ := mem_image.mp hb
      exact (mem_erase.mp (placed i hi)).1 e
    simp [F, card_insert_of_not_mem fresh, card_image_of_injOn inj]
  have deficit_bound (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : 0 < j) :
      countLevel A (p^j) ≤ countLevel F (p^j) + (R.filter (fun i => p ∈ C i)).card := by
    let Lp := L.filter (fun i => p ∈ C i ∧ p^j ∣ i.1)
    let Rp := R.filter (fun i => p ∈ C i)
    let E := (A.erase a₀).filter (p^j ∣ ·)
    have route : E.card ≤ Lp.card + Rp.card := by
      have into : E.card ≤ (Lp ∪ Rp).card := by
        apply card_le_card_of_injOn (fun a => (a, decide (p ∈ G a)))
        · intro a ha
          obtain ⟨ae,ad⟩ := mem_filter.mp ha
          have aA := mem_of_mem_erase ae
          have pf := Nat.mem_primeFactors.mpr ⟨hp,
            (dvd_pow_self p (Nat.ne_of_gt hj)).trans ad,(bounds a aA).1.ne'⟩
          have hs : (a, decide (p ∈ G a)) ∈ S := mem_product.mpr ⟨ae,mem_univ _⟩
          have pc : p ∈ C (a, decide (p ∈ G a)) := by
            by_cases h : p ∈ G a
            · simp [C,h]
            · have u := (parts a aA).2.1
              rw [← u,mem_union] at pf
              simp [C,h,pf.resolve_left h]
          have nonzero := card_pos.mpr ⟨p,pc⟩
          apply mem_union.mpr
          by_cases big : 2 ≤ (C (a, decide (p ∈ G a))).card
          · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,big⟩,pc,ad⟩)
          · exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨hs,by omega⟩,pc⟩)
        · intro a _ b _ eq
          exact congrArg Prod.fst eq
      exact into.trans (card_union_le _ _)
    have placed_level : Lp.image f ⊆ F.filter (p^j ∣ ·) := by
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      obtain ⟨il,pc,ad⟩ := mem_filter.mp hi
      have factor := (hp.pow_dvd_iff_le_factorization (bounds i.1 (source i (mem_filter.mp il).1)).1.ne').mp ad
      have d := (pow_dvd_pow p factor).trans (dvd_prod_of_mem (fun p => p^i.1.factorization p) pc)
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_image.mpr ⟨i,il,rfl⟩),
        d.trans (mem_filter.mp (mem_of_mem_erase (placed i il))).2⟩
    have enough : Lp.card + (if p^j ∣ a₀ then 1 else 0) ≤ countLevel F (p^j) := by
      have img := card_image_of_injOn (inj.mono (filter_subset _ _ : Lp ⊆ L))
      split
      · rename_i div
        have fresh : b₀ ∉ Lp.image f := by
          intro hb
          obtain ⟨i,hi,e⟩ := mem_image.mp hb
          exact (mem_erase.mp (placed i (mem_filter.mp hi).1)).1 e
        have inc : insert b₀ (Lp.image f) ⊆ F.filter (p^j ∣ ·) :=
          insert_subset (mem_filter.mpr ⟨mem_insert_self ..,div.trans bdiv⟩) placed_level
        have le := card_le_card inc
        rw [card_insert_of_not_mem fresh,img] at le
        exact le
      · have le := card_le_card placed_level
        rw [img] at le
        exact le
    have eq : countLevel A (p^j) = E.card + (if p^j ∣ a₀ then 1 else 0) := by
      unfold countLevel
      nth_rw 1 [← insert_erase ha₀]
      by_cases div : p^j ∣ a₀ <;> simp [E,filter_insert,div,Nat.add_comm]
    change _ ≤ _ + Rp.card
    rw [eq]
    omega
  have sums : (∑ p ∈ primesTo M, (R.filter (fun i => p ∈ C i)).card) ≤ R.card := by
    simp only [card_filter]
    rw [sum_comm]
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro i hi
    rw [← card_filter]
    have eq := (mem_filter.mp hi).2
    exact (card_le_card (fun p hp => (mem_filter.mp hp).2)).trans (by omega)
  have dis : Disjoint L R := disjoint_left.mpr fun i hi hr => by
    have := (mem_filter.mp hi).2
    have := (mem_filter.mp hr).2
    omega
  have count : L.card + R.card ≤ S.card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have estimate : (∑ p ∈ primesTo M,
      (exponentsTo M p).sup (fun j => countLevel A (p^j)-countLevel F (p^j))) ≤ R.card := by
    refine (sum_le_sum (fun p hp => ?_)).trans sums
    apply Finset.sup_le
    intro j hj
    have := deficit_bound p (mem_filter.mp hp).2 j (mem_Icc.mp (mem_filter.mp hj).1).1
    omega
  rw [H_deficit_formula A M s bounds]
  apply le_trans (b := F.card + ∑ p ∈ primesTo M,
      (exponentsTo M p).sup (fun j => countLevel A (p^j)-countLevel F (p^j)))
  · exact Nat.sInf_le ⟨F,sub,rfl⟩
  · change _ ≤ k
    omega

/-- Product-divisibility consequence of the finite cubic covering theorem. -/
theorem tau_le_two_sub_one_of_cube (A : Finset ℕ) (M s : ℕ) (ne : A.Nonempty)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (large : (2*A.card-1)^3 ≤ M) :
    tau A (window s M) ≤ 2*A.card-1 :=
  (tau_le_H s bounds).trans (H_le_two_sub_one_of_cube A M s ne bounds large)

end Erdos708
