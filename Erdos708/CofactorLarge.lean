import Erdos708.CofactorPlacement
import Erdos708.GroupCompositeRepair

namespace Erdos708
open Finset

/-- REPORT §1, sharp large-quotient case of Theorem 1. Outside the
cofactor groups, divisibility by a product of two primes also allows
a single prime, by padding with an arbitrary second prime. -/
theorem tau_le_large_cofactor_groups (k : ℕ) :
    ∃ N : ℕ, ∀ (A G : Finset ℕ) (M s : ℕ) (d p r : ℕ → ℕ),
      M ∈ A → (∀ a ∈ A, 0 < a ∧ a ≤ M) → G ⊆ A → (G.image d).card ≤ k →
      (∀ a ∈ A, (p a).Prime ∧ (r a).Prime) →
      (∀ a ∈ G, 0 < d a ∧ N ≤ M / d a ∧ p a ≤ r a ∧ a = (p a*r a)*d a) →
      (∀ a ∈ A, a ∉ G → a ∣ p a*r a) →
      tau A (window s M) ≤ 2*A.card-1 := by
  classical
  obtain ⟨N,place⟩ := bounded_cofactor_placement k 1
  refine ⟨N,?_⟩
  intro A G M s d p r hm bounds sub groups prime split small
  have cap := interval_multiple_capacity s M M 1 (bounds M hm).1 (by simp)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < ((window s M).filter (M ∣ ·)).card from cap)
  let S := A.erase M
  let T := G.erase M
  have ts : T ⊆ S := erase_subset_erase M sub
  have ta : T ⊆ A := ts.trans (erase_subset _ _)
  have tg : T ⊆ G := erase_subset _ _
  obtain ⟨f,inj,hf⟩ := place T {b} s M d p r
    ((card_le_card (image_mono d tg)).trans groups) (by simp)
    (fun a ha => ⟨(split a (tg ha)).1,(split a (tg ha)).2.1⟩)
    (fun a ha => ⟨(prime a (ta ha)).1,(prime a (ta ha)).2,(split a (tg ha)).2.2.1⟩)
    (fun a ha => ⟨(split a (tg ha)).2.2.2,(bounds a (ta ha)).2⟩)
  let label := fun a => p a*d a
  let P := S.toList.map r ++ (S \ T).toList.map p
  have prodP : P.prod = S.prod r * (S \ T).prod p := by
    simp only [P,List.prod_append,prod_map_toList]
  have whole : S.prod id ∣ T.prod label * P.prod := by
    have a : T.prod id = T.prod label * T.prod r := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro x hx
      change x = p x*d x*r x
      exact (split x (tg hx)).2.2.2.trans (by ac_rfl)
    have b' : (S \ T).prod id ∣ (S \ T).prod p * (S \ T).prod r := by
      rw [← prod_mul_distrib]
      apply prod_dvd_prod_of_dvd
      intro x hx
      obtain ⟨xs,xt⟩ := mem_sdiff.mp hx
      exact small x (mem_of_mem_erase xs) (fun h => xt (mem_erase.mpr ⟨(mem_erase.mp xs).1,h⟩))
    have parts (g : ℕ → ℕ) : S.prod g = T.prod g * (S \ T).prod g := by
      rw [← prod_union disjoint_sdiff,union_sdiff_of_subset ts]
    rw [parts id,a,prodP,parts r]
    exact (mul_dvd_mul (dvd_refl _) b').trans (by apply dvd_of_eq; ac_rfl)
  apply tau_le_coprime_assignment A s M b M (univ : Finset T) (fun i => label i.val) f P
    bounds (mem_filter.mp hb).1 (mem_filter.mp hb).2
  · intro i _
    exact ⟨(hf i).1,by simpa using (hf i).2.1,(hf i).2.2⟩
  · intro i _ j _ ne eq
    exact (ne (inj eq)).elim
  · rw [prod_coe_sort T label,mul_assoc,← mul_prod_erase A id hm]
    exact mul_dvd_mul (dvd_refl _) whole
  · have ht := card_sdiff_add_card_eq_card ts
    have hs : S.card = A.card - 1 := card_erase_of_mem hm
    have ap := card_pos.mpr (show A.Nonempty from ⟨M,hm⟩)
    simp only [P,card_univ,Fintype.card_coe,List.length_append,List.length_map,length_toList]
    omega
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact (prime a (mem_of_mem_erase (mem_toList.mp ha))).2
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact (prime a (mem_of_mem_erase (mem_sdiff.mp (mem_toList.mp ha)).1)).1

end Erdos708
