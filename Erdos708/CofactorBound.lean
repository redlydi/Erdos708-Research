import Erdos708.CofactorPlacement
import Erdos708.GroupCompositeRepair
import Erdos708.Cubic

namespace Erdos708
open Finset

private theorem cofactor_gap (f : ℕ → ℕ) (k a : ℕ) :
    ∃ B : ℕ, ∀ S : Finset ℕ, S.card ≤ k →
      ∃ z : ℕ, a ≤ z ∧ z ≤ B ∧ ∀ x ∈ S, x < z ∨ f z ≤ x := by
  induction k generalizing a with
  | zero =>
    refine ⟨a,fun S hs => ⟨a,le_rfl,le_rfl,?_⟩⟩
    simp [card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)]
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih (max a (f a))
    refine ⟨max a B,?_⟩
    intro S hs
    by_cases gap : ∀ x ∈ S, x < a ∨ f a ≤ x
    · exact ⟨a,le_rfl,le_max_left _ _,gap⟩
    push_neg at gap
    obtain ⟨x,hx,_,lt⟩ := gap
    obtain ⟨z,lo,hi,hz⟩ := hB (S.erase x) (by rw [card_erase_of_mem hx]; omega)
    refine ⟨z,(le_max_left _ _).trans lo,hi.trans (le_max_right _ _),?_⟩
    intro y hy
    by_cases e : y = x
    · subst y
      exact Or.inl (lt.trans_le ((le_max_right _ _).trans lo))
    exact hz y (mem_erase.mpr ⟨e,hy⟩)

private theorem cofactor_reserve (U : Finset ℕ) (M s m : ℕ)
    (bounds : ∀ a ∈ U, 0 < a ∧ a ≤ M) (size : U.card ≤ m) :
    ∃ F ⊆ window s M, U.prod id ∣ F.prod id ∧ F.card ≤ (2*m+1)^3 := by
  by_cases ne : U.Nonempty
  swap
  · exact ⟨∅,empty_subset _,by simp [not_nonempty_iff_eq_empty.mp ne],by simp⟩
  have whole : Admissible U (window s M) :=
    admissible_of_covers (fun a ha => (bounds a ha).1.ne')
      (fun _ hb => (Nat.zero_lt_of_lt (mem_Ioc.mp hb).1).ne')
      (fun a ha => (bounds a ha).2) (whole_window_covers s bounds)
  have ex : (sizes (window s M) (Admissible U)).Nonempty :=
    ⟨_,window s M,Subset.rfl,whole,rfl⟩
  obtain ⟨F,sub,div,card⟩ := Nat.sInf_mem ex
  refine ⟨F,sub,div,?_⟩
  change F.card = tau U (window s M) at card
  rw [card]
  by_cases large : (2*U.card-1)^3 ≤ M
  · refine (tau_le_two_sub_one_of_cube U M s ne bounds large).trans ?_
    exact le_trans (show 2*U.card-1 ≤ 2*m+1 by omega)
      (Nat.le_self_pow (by decide : 3 ≠ 0) _)
  · exact (tau_le_H s bounds).trans ((H_le_window_length s bounds).trans
      ((le_of_not_ge large).trans (Nat.pow_le_pow_left (by omega) 3)))

set_option maxHeartbeats 4000000 in
/-- REPORT §1 Theorem 1. No growth assumption on M/d. All small groups
are covered together before the simultaneous Hall assignment. -/
theorem tau_le_bounded_cofactor_groups (k : ℕ) :
    ∃ C : ℕ, ∀ (A G : Finset ℕ) (M s : ℕ) (d p r : ℕ → ℕ),
      (∀ a ∈ A, 0 < a ∧ a ≤ M) → G ⊆ A → (G.image d).card ≤ k →
      (∀ a ∈ A, (p a).Prime ∧ (r a).Prime) →
      (∀ a ∈ G, 0 < d a ∧ p a ≤ r a ∧ a = (p a*r a)*d a) →
      (∀ a ∈ A, a ∉ G → a ∣ p a*r a) →
      tau A (window s M) ≤ 2*A.card+C := by
  classical
  choose N place using bounded_cofactor_placement k
  let cost := fun z : ℕ => (2*(k*z)+1)^3
  obtain ⟨B,gap⟩ := cofactor_gap (fun z => N (cost z)) k 1
  refine ⟨cost B,?_⟩
  intro A G M s d p r bounds sub groups prime split small
  let L := fun c => M/c
  obtain ⟨z,_,zb,hz⟩ := gap ((G.image d).image L) (card_image_le.trans groups)
  let U := G.filter (fun a => L (d a) < z)
  let T := G \ U
  let R := A \ G
  have ug : U ⊆ G := filter_subset _ _
  have tg : T ⊆ G := sdiff_subset
  have usize : U.card ≤ k*z := by
    calc
      _ ≤ (G.image d ×ˢ range z).card := by
        apply card_le_card_of_injOn (fun a => (d a,p a*r a))
        · intro a ha
          obtain ⟨dp,_,e⟩ := split a (ug ha)
          have le : p a*r a ≤ M/d a :=
            (Nat.le_div_iff_mul_le dp).mpr (e.symm.le.trans (bounds a (sub (ug ha))).2)
          exact mem_product.mpr ⟨mem_image_of_mem d (ug ha),
            mem_range.mpr (le.trans_lt (mem_filter.mp ha).2)⟩
        · intro a ha b hb e
          exact (split a (ug ha)).2.2.trans
            ((congrArg (fun x : ℕ×ℕ => x.2*x.1) e).trans (split b (ug hb)).2.2.symm)
      _ ≤ _ := by rw [card_product,card_range]; exact Nat.mul_le_mul_right z groups
  obtain ⟨F,fi,fd,fc⟩ := cofactor_reserve U M s (k*z)
    (fun a ha => bounds a (sub (ug ha))) usize
  obtain ⟨f,inj,hf⟩ := place (cost z) T F s M d p r
    ((card_le_card (image_mono d tg)).trans groups) fc
    (by
      intro a ha
      refine ⟨(split a (tg ha)).1,?_⟩
      exact (hz _ (mem_image_of_mem L (mem_image_of_mem d (tg ha)))).resolve_left
        (fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨tg ha,h⟩)))
    (fun a ha => ⟨(prime a (sub (tg ha))).1,(prime a (sub (tg ha))).2,(split a (tg ha)).2.1⟩)
    (fun a ha => ⟨(split a (tg ha)).2.2,(bounds a (sub (tg ha))).2⟩)
  let W := univ.image f
  have dis : Disjoint F W := disjoint_left.mpr (by
    intro b hb hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact (hf i).2.1 hb)
  have wi : W ⊆ window s M := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact (hf i).1
  let P := T.toList.map r ++ R.toList.map p ++ R.toList.map r
  have pp : ∀ q ∈ P, q.Prime := by
    intro q hq
    rcases List.mem_append.mp hq with h|h
    · rcases List.mem_append.mp h with h|h
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
        exact (prime a (sub (tg (mem_toList.mp ha)))).2
      · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
        exact (prime a (mem_sdiff.mp (mem_toList.mp ha)).1).1
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact (prime a (mem_sdiff.mp (mem_toList.mp ha)).1).2
  have td : T.prod id ∣ W.prod id * T.prod r := by
    let label := fun a => p a*d a
    have e : T.prod id = T.prod label * T.prod r := by
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro x hx
      change x = p x*d x*r x
      exact (split x (tg hx)).2.2.trans (by ac_rfl)
    rw [e]
    apply mul_dvd_mul _ (dvd_refl _)
    rw [← prod_coe_sort T label]
    unfold W
    rw [prod_image inj.injOn]
    exact prod_dvd_prod_of_dvd _ _ (fun i _ => (hf i).2.2)
  have rd : R.prod id ∣ R.prod p * R.prod r := by
    rw [← prod_mul_distrib]
    exact prod_dvd_prod_of_dvd _ _ (fun a ha => small a (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2)
  have cov : A.prod id ∣ (F ∪ W).prod id * P.prod := by
    have e : A.prod id = (U.prod id * T.prod id) * R.prod id := by
      unfold T R
      rw [← prod_union disjoint_sdiff,union_sdiff_of_subset ug,
        ← prod_union disjoint_sdiff,union_sdiff_of_subset sub]
    rw [e,prod_union dis]
    simp only [P,List.prod_append,prod_map_toList]
    exact (mul_dvd_mul (mul_dvd_mul fd td) rd).trans (by apply dvd_of_eq; ac_rfl)
  refine (tau_le_prime_completion A (F ∪ W) s M P bounds (union_subset fi wi) cov pp).trans ?_
  have wc : W.card = T.card := by simp [W,card_image_of_injective _ inj]
  have tr : T.card + R.card ≤ A.card := by
    have h : R.card + G.card = A.card := card_sdiff_add_card_eq_card sub
    have := card_le_card tg
    omega
  have cb : F.card ≤ cost B := fc.trans (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left k zb)) _) _)
  rw [card_union_of_disjoint dis,wc]
  simp only [P,List.length_append,List.length_map,length_toList]
  omega

end Erdos708
