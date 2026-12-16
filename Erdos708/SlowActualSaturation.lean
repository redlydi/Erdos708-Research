import Erdos708.SlowActualSource

namespace Erdos708
open Finset
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§3 (4). Sum the checked saturated-profile comparison over the actual
profiles of the retained source. The target consists of all saturated
profiles and has no squarefreeness or rank restriction.
-/

/-- §3 (4), applied to the actual saturated part of a retained source. -/
theorem slow_actual_saturated_source_payment
    (s M U : ℕ) (A D : Finset ℕ) (ell : ℝ) (z : ℕ → ℝ)
    (src : A ⊆ window 0 M) (sub : D ⊆ A)
    (half : 2*A.card ≤ M) (ne : A.Nonempty)
    (hu : 2 ≤ U) (um : U ≤ M) (vl : 20 ≤ Real.log (U:ℝ)) (el : 21 ≤ ell)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (sf : ∀ a ∈ D, ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
    (long : ∀ a ∈ D,
      Real.exp (200*ell*Real.log (U:ℝ))^2 ≤ (M:ℝ)/slowActualProfile U a)
    (good : 0 ≤ objective A (window s M) (slowActualLoad M z)) :
    let profile := slowActualProfile U
    let core := slowActualLoad U z
    let Z := slowActualLoad M z
    let C := D.filter (fun a => 1 ≤ core (profile a))
    let J := (window s M).filter (fun b => 1 ≤ core (profile b))
    (∑ a ∈ C, Z a) - (∑ b ∈ J, max (Z b-1) 0) ≤
      2*(C.card:ℝ) + 4*(5*Real.exp (9/10)*Real.exp (-90*ell))*
        ((A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card))) := by
  classical
  intro profile core Z C J
  let F := C.image profile
  let S := fun (X : Finset ℕ) (h : ℕ) =>
    X.filter (fun b => h ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
  have pos (a : ℕ) (ha : a ∈ D) : 0 < a := (mem_Ioc.mp (src (sub ha))).1
  have data (h : ℕ) (hh : h ∈ F) :
      0 < h ∧ (∀ p : ℕ, p.Prime → p ∣ h → p ∈ primesTo U) ∧
        1 ≤ core h ∧ Real.exp (200*ell*Real.log (U:ℝ))^2 ≤ (M:ℝ)/h := by
    obtain ⟨a,ac,rfl⟩ := mem_image.mp hh
    have ad := (mem_filter.mp ac).1
    have hp := slowActualProfile_spec U a (pos a ad)
    exact ⟨hp.1,hp.2.2.1,(mem_filter.mp ac).2,long a ad⟩
  have exact_profile (X : Finset ℕ) (xp : ∀ b ∈ X, 0 < b)
      (h : ℕ) (hh : h ∈ F) (b : ℕ) (bh : b ∈ S X h) : profile b = h := by
    obtain ⟨bx,hd,clean⟩ := mem_filter.mp bh
    exact (slow_exact_profile_partition U b (xp b bx)).unique
      (slowActualProfile_spec U b (xp b bx))
      ⟨(data h hh).1,hd,(data h hh).2.1,clean⟩
  have dis (X : Finset ℕ) (xp : ∀ b ∈ X, 0 < b) :
      Set.PairwiseDisjoint (↑F : Set ℕ) (S X) := by
    intro h hh k hk different
    apply disjoint_left.mpr
    intro b bh bk
    exact different ((exact_profile X xp h hh b bh).symm.trans
      (exact_profile X xp k hk b bk))
  have cover : F.biUnion (S D) = C := by
    ext a
    constructor
    · intro am
      obtain ⟨h,hh,ah⟩ := mem_biUnion.mp am
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp ah).1,?_⟩
      rw [exact_profile D pos h hh a ah]
      exact (data h hh).2.2.1
    · intro ac
      have ad := (mem_filter.mp ac).1
      have hp := slowActualProfile_spec U a (pos a ad)
      exact mem_biUnion.mpr ⟨profile a,mem_image.mpr ⟨a,ac,rfl⟩,
        mem_filter.mpr ⟨ad,hp.2.1,hp.2.2.2⟩⟩
  have source_sum : (∑ h ∈ F, ∑ a ∈ S D h, Z a) = ∑ a ∈ C, Z a := by
    rw [← sum_biUnion (dis D pos),cover]
  have source_card : (∑ h ∈ F, ((S D h).card:ℝ)) = (C.card:ℝ) := by
    have eq := card_biUnion (dis D pos)
    rw [cover] at eq
    exact_mod_cast eq.symm
  have ipos (b : ℕ) (hb : b ∈ window s M) : 0 < b :=
    (Nat.zero_le s).trans_lt (mem_Ioc.mp hb).1
  have target : (∑ h ∈ F, ∑ b ∈ S (window s M) h, max (Z b-1) 0) ≤
      ∑ b ∈ J, max (Z b-1) 0 := by
    rw [← sum_biUnion (dis (window s M) ipos)]
    apply sum_le_sum_of_subset_of_nonneg
    · intro b bm
      obtain ⟨h,hh,bh⟩ := mem_biUnion.mp bm
      apply mem_filter.mpr
      refine ⟨(mem_filter.mp bh).1,?_⟩
      rw [exact_profile (window s M) ipos h hh b bh]
      exact (data h hh).2.2.1
    · intro b _ _
      exact le_max_right _ _
  have payment := slow_retained_saturation A D F s M U ell z src sub half ne
    hu um vl el price (by
      intro a ad p pm
      obtain ⟨pm,pu⟩ := mem_sdiff.mp pm
      have up : U < p := by
        by_contra no
        apply pu
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp pm).2⟩
      exact sf a ad p pm up)
    (fun h hh => (data h hh).1) (fun h hh => (data h hh).2.1)
    (fun h hh => (data h hh).2.2.2) good (fun h hh => (data h hh).2.2.1)
  change (∑ h ∈ F, ∑ a ∈ S D h, Z a) -
    (∑ h ∈ F, ∑ b ∈ S (window s M) h, max (Z b-1) 0) ≤ _ at payment
  rw [source_sum,source_card,one_mul] at payment
  linarith only [payment,target]

end
end Erdos708
