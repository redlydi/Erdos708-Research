import Erdos708.Interpolation

namespace Erdos708
open Finset

noncomputable section

def stage4Trunc (f : Finset ℕ → ℝ) (k : ℕ) (B : Finset ℕ) : ℝ :=
  ∑ S ∈ B.powerset.filter (fun S => S.card < k), maskDelta f S

def stage4Down (f : Finset ℕ → ℝ) (k : ℕ) (D : Finset ℕ) : ℝ :=
  ∑ S ∈ D.powerset.filter (fun S => S.card < k), max (maskDelta f S) 0

def stage4Up (f : Finset ℕ → ℝ) (k : ℕ) (D : Finset ℕ) : ℝ :=
  (k:ℝ) + ∑ S ∈ D.powerset.filter (fun S => S.card < k), max (-maskDelta f S) 0

def stage4Lower (f : Finset ℕ → ℝ) (k : ℕ) (B : Finset ℕ) : ℝ :=
  stage4Trunc f k B - ∑ D ∈ B.powersetCard k, stage4Down f k D

def stage4Upper (f : Finset ℕ → ℝ) (k : ℕ) (B : Finset ℕ) : ℝ :=
  stage4Trunc f k B + ∑ D ∈ B.powersetCard k, stage4Up f k D

private theorem kface_extension (B S : Finset ℕ) (k : ℕ)
    (sub : S ⊆ B) (lo : S.card ≤ k) (hi : k ≤ B.card) :
    ∃ D ∈ B.powersetCard k, S ⊆ D := by
  have dis0 : Disjoint S (B \ S) := disjoint_sdiff
  have u0 : S ∪ (B \ S) = B := by
    ext i
    simp only [mem_union,mem_sdiff]
    constructor
    · rintro (hi|hi)
      · exact sub hi
      · exact hi.1
    · intro hi
      by_cases h : i ∈ S
      · exact Or.inl h
      · exact Or.inr ⟨hi,h⟩
  have ec := card_union_of_disjoint dis0
  rw [u0] at ec
  have h : k-S.card ≤ (B \ S).card := by omega
  obtain ⟨T,ts,tc⟩ := exists_subset_card_eq h
  have dis : Disjoint S T := disjoint_left.mpr fun i hi ht => (mem_sdiff.mp (ts ht)).2 hi
  refine ⟨S ∪ T,mem_powersetCard.mpr ⟨union_subset sub (ts.trans sdiff_subset),?_⟩,subset_union_left⟩
  rw [card_union_of_disjoint dis,tc]
  omega

private theorem low_faces_paid (B : Finset ℕ) (k : ℕ) (a : Finset ℕ → ℝ)
    (kn : k ≤ B.card) (pos : ∀ S, 0 ≤ a S) :
    (∑ S ∈ B.powerset.filter (fun S => S.card < k), a S) ≤
      ∑ D ∈ B.powersetCard k, ∑ S ∈ D.powerset.filter (fun S => S.card < k), a S := by
  classical
  let L := B.powerset.filter (fun S => S.card < k)
  let K := B.powersetCard k
  have eq (D : Finset ℕ) (hd : D ∈ K) :
      (∑ S ∈ D.powerset.filter (fun S => S.card < k), a S) =
      ∑ S ∈ L, if S ⊆ D then a S else 0 := by
    rw [← sum_filter]
    congr 1
    ext S
    have db := (mem_powersetCard.mp hd).1
    simp only [L,mem_filter,mem_powerset]
    exact ⟨fun h => ⟨⟨h.1.trans db,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  change L.sum a ≤ ∑ D ∈ K, _
  rw [sum_congr rfl eq,sum_comm]
  apply sum_le_sum
  intro S hs
  have h := mem_filter.mp hs
  obtain ⟨D,hd,sd⟩ := kface_extension B S k (mem_powerset.mp h.1) h.2.le kn
  have l := single_le_sum (f := fun D => if S ⊆ D then a S else 0)
    (fun D _ => by change 0 ≤ if S ⊆ D then a S else 0; by_cases h : S ⊆ D <;> simp [h,pos]) hd
  simpa only [if_pos sd] using l

private theorem all_vertices_paid (B : Finset ℕ) (k : ℕ)
    (kp : 0 < k) (kn : k ≤ B.card) :
    B.card ≤ k*(B.powersetCard k).card := by
  have sub : B ⊆ (B.powersetCard k).biUnion id := by
    intro i hi
    obtain ⟨D,hd,sd⟩ := kface_extension B {i} k (singleton_subset_iff.mpr hi) (by simpa using kp) kn
    exact mem_biUnion.mpr ⟨D,hd,sd (mem_singleton_self i)⟩
  have h := (card_le_card sub).trans card_biUnion_le
  calc
    B.card ≤ ∑ D ∈ B.powersetCard k, D.card := h
    _ = ∑ _D ∈ B.powersetCard k, k := sum_congr rfl fun D hd => (mem_powersetCard.mp hd).2
    _ = _ := by simp [Nat.nsmul_eq_mul,Nat.mul_comm]

private theorem sum_powerset_cards (B : Finset ℕ) :
    (∑ S ∈ B.powerset, (S.card:ℝ)) = (B.card:ℝ)*2^(B.card-1) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    rw [sum_powerset_insert hi]
    have eq : (∑ S ∈ B.powerset, ((insert i S).card:ℝ)) =
        ∑ S ∈ B.powerset, ((S.card:ℝ)+1) := by
      apply sum_congr rfl
      intro S hs
      rw [card_insert_of_not_mem (fun h => hi (mem_powerset.mp hs h)),Nat.cast_add,Nat.cast_one]
    rw [eq,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_powerset,
      Nat.cast_pow,Nat.cast_ofNat,ih,card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one]
    simp only [Nat.add_sub_cancel]
    by_cases h : B.card=0
    · simp [h]
    · have p : (2:ℝ)^B.card = 2^(B.card-1)*2 := by
        conv_lhs => rw [show B.card = B.card-1+1 by omega,pow_succ]
      rw [p]
      ring

private theorem sum_powerset_two (B : Finset ℕ) :
    (∑ S ∈ B.powerset, (2:ℝ)^S.card) = 3^B.card := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    rw [sum_powerset_insert hi]
    have e : (∑ S ∈ B.powerset, (2:ℝ)^(insert i S).card) =
        ∑ S ∈ B.powerset, 2*(2:ℝ)^S.card := by
      apply sum_congr rfl
      intro S hs
      rw [card_insert_of_not_mem (fun h => hi (mem_powerset.mp hs h)),pow_succ,mul_comm]
    rw [e,← mul_sum,ih,card_insert_of_not_mem hi,pow_succ]
    ring

private theorem nested_powerset_cards (B : Finset ℕ) :
    (∑ S ∈ B.powerset, ∑ T ∈ S.powerset, (T.card:ℝ)) =
      (B.card:ℝ)*3^(B.card-1) := by
  induction B using Finset.induction_on with
  | empty => simp
  | @insert i B hi ih =>
    rw [sum_powerset_insert hi]
    have eq : (∑ S ∈ B.powerset, ∑ T ∈ (insert i S).powerset, (T.card:ℝ)) =
      ∑ S ∈ B.powerset, (2*(∑ T ∈ S.powerset, (T.card:ℝ)) + 2^S.card) := by
      apply sum_congr rfl
      intro S hs
      have nis : i ∉ S := fun h => hi (mem_powerset.mp hs h)
      rw [sum_powerset_insert nis]
      have e : (∑ T ∈ S.powerset, ((insert i T).card:ℝ)) =
          ∑ T ∈ S.powerset, ((T.card:ℝ)+1) := by
        apply sum_congr rfl
        intro T ht
        rw [card_insert_of_not_mem (fun h => nis (mem_powerset.mp ht h)),Nat.cast_add,Nat.cast_one]
      rw [e,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
      ring
    rw [eq,sum_add_distrib,← mul_sum,ih,sum_powerset_two,card_insert_of_not_mem hi,Nat.cast_add,Nat.cast_one]
    simp only [Nat.add_sub_cancel]
    by_cases h : B.card=0
    · simp [h]
    · have p : (3:ℝ)^B.card = 3^(B.card-1)*3 := by
        conv_lhs => rw [show B.card = B.card-1+1 by omega,pow_succ]
      rw [p]
      ring

theorem stage4_polynomial_sandwich (f : Finset ℕ → ℝ) (k : ℕ) (B : Finset ℕ)
    (kp : 0 < k) (pos : 0 ≤ f B) (bounded : f B ≤ B.card) :
    stage4Lower f k B ≤ f B ∧ f B ≤ stage4Upper f k B ∧
    stage4Upper f k B - stage4Lower f k B =
      ∑ D ∈ B.powersetCard k, (stage4Down f k D+stage4Up f k D) := by
  classical
  have width : stage4Upper f k B-stage4Lower f k B =
      ∑ D ∈ B.powersetCard k, (stage4Down f k D+stage4Up f k D) := by
    unfold stage4Upper stage4Lower
    rw [sum_add_distrib]
    ring
  refine ⟨?_,?_,width⟩
  · by_cases small : B.card < k
    · have low : B.powerset.filter (fun S => S.card < k) = B.powerset :=
        filter_true_of_mem fun S hs => (card_le_card (mem_powerset.mp hs)).trans_lt small
      have high : B.powersetCard k = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨D,hd⟩
        obtain ⟨sub,dc⟩ := mem_powersetCard.mp hd
        have l := card_le_card sub
        omega
      simp [stage4Lower,stage4Trunc,low,high,mask_interpolation]
    · have a := low_faces_paid B k (fun S => max (maskDelta f S) 0)
        (le_of_not_gt small) (fun _ => le_max_right _ _)
      have b : stage4Trunc f k B ≤
          ∑ S ∈ B.powerset.filter (fun S => S.card < k), max (maskDelta f S) 0 :=
        sum_le_sum fun _ _ => le_max_left _ _
      change _ ≤ ∑ D ∈ B.powersetCard k, stage4Down f k D at a
      unfold stage4Lower
      linarith only [a,b,pos]
  · by_cases small : B.card < k
    · have low : B.powerset.filter (fun S => S.card < k) = B.powerset :=
        filter_true_of_mem fun S hs => (card_le_card (mem_powerset.mp hs)).trans_lt small
      have high : B.powersetCard k = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨D,hd⟩
        obtain ⟨sub,dc⟩ := mem_powersetCard.mp hd
        have l := card_le_card sub
        omega
      simp [stage4Upper,stage4Trunc,low,high,mask_interpolation]
    · have kn := le_of_not_gt small
      have a := low_faces_paid B k (fun S => max (-maskDelta f S) 0) kn
        (fun _ => le_max_right _ _)
      have b : -stage4Trunc f k B ≤
          ∑ S ∈ B.powerset.filter (fun S => S.card < k), max (-maskDelta f S) 0 := by
        unfold stage4Trunc
        rw [← sum_neg_distrib]
        exact sum_le_sum fun _ _ => le_max_left _ _
      have h : (B.card:ℝ) ≤ (k:ℝ)*(B.powersetCard k).card := by
        exact_mod_cast all_vertices_paid B k kp kn
      unfold stage4Upper stage4Up
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm]
      linarith only [a,b,h,bounded]

theorem stage4_delta_card_bound (f : Finset ℕ → ℝ) (B : Finset ℕ)
    (bounds : ∀ S ⊆ B, 0 ≤ f S ∧ f S ≤ S.card) :
    |maskDelta f B| ≤ (B.card:ℝ)*2^(B.card-1) := by
  unfold maskDelta
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← sum_powerset_cards B]
  apply sum_le_sum
  intro S hs
  obtain ⟨p,q⟩ := bounds S (mem_powerset.mp hs)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg p]
  exact q

theorem stage4_top_coefficient_bound (f : Finset ℕ → ℝ) (B : Finset ℕ)
    (bounds : ∀ S ⊆ B, 0 ≤ f S ∧ f S ≤ S.card) :
    stage4Down f B.card B + stage4Up f B.card B ≤
      (B.card:ℝ)+(B.card:ℝ)*3^(B.card-1) := by
  let L := B.powerset.filter (fun S => S.card < B.card)
  have e : (∑ S ∈ L, max (maskDelta f S) 0)+
      (∑ S ∈ L, max (-maskDelta f S) 0) = ∑ S ∈ L, |maskDelta f S| := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro S _
    by_cases h : 0 ≤ maskDelta f S
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero,abs_of_nonneg h]
    · have hn := le_of_not_ge h
      rw [max_eq_right hn,max_eq_left (neg_nonneg.mpr hn),zero_add,abs_of_nonpos hn]
  have a : (∑ S ∈ L, |maskDelta f S|) ≤ ∑ S ∈ B.powerset, |maskDelta f S| :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => abs_nonneg _)
  have b : (∑ S ∈ B.powerset, |maskDelta f S|) ≤
      ∑ S ∈ B.powerset, ∑ T ∈ S.powerset, (T.card:ℝ) := by
    apply sum_le_sum
    intro S hs
    rw [sum_powerset_cards S]
    exact stage4_delta_card_bound f S (fun T ts => bounds T (ts.trans (mem_powerset.mp hs)))
  rw [nested_powerset_cards B] at b
  unfold stage4Down stage4Up
  change L.sum (fun S => max (maskDelta f S) 0) + ((B.card:ℝ)+L.sum (fun S => max (-maskDelta f S) 0)) ≤ _
  linarith only [a,b,e]

theorem stage4_coefficient_base (k : ℕ) :
    (k:ℝ)+(k:ℝ)*3^(k-1) ≤ (4:ℝ)^k := by
  have big (m : ℕ) : ((m:ℝ)+3)+((m:ℝ)+3)*3^(m+2) ≤ (4:ℝ)^(m+3) := by
    induction m with
    | zero => norm_num
    | succ m ih =>
      have e3 : (3:ℝ)^(m.succ+2) = 3^(m+2)*3 := by
        rw [show m.succ+2=m+2+1 by omega,pow_succ]
      have e4 : (4:ℝ)^(m.succ+3) = 4^(m+3)*4 := by
        rw [show m.succ+3=m+3+1 by omega,pow_succ]
      rw [e3,e4,Nat.cast_succ]
      have h1 : 0 ≤ (m:ℝ)*3^(m+2) := by positivity
      have h2 : 0 ≤ (m:ℝ) := by positivity
      nlinarith only [ih,h1,h2]
  by_cases h : 3 ≤ k
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
    subst k
    rw [show 3+m-1=m+2 by omega,show 3+m=m+3 by omega]
    push_cast
    exact big m
  · have cases : k=0 ∨ k=1 ∨ k=2 := by omega
    rcases cases with rfl|rfl|rfl <;> norm_num

theorem stage4_hinge_sandwich (B : Finset ℕ) (w : ℕ → ℝ) (k : ℕ)
    (kp : 0 < k) (prices : ∀ i ∈ B, 0 ≤ w i ∧ w i ≤ 1) :
    let f := fun S : Finset ℕ => max (S.sum w-1) 0
    stage4Lower f k B ≤ f B ∧ f B ≤ stage4Upper f k B ∧
    (∀ S ⊆ B, S.card < k → |maskDelta f S| ≤ (4:ℝ)^S.card) ∧
    (∀ D ∈ B.powersetCard k,
      stage4Down f k D + stage4Up f k D ≤ (4:ℝ)^k) := by
  intro f
  have bounds (S : Finset ℕ) (sub : S ⊆ B) : 0 ≤ f S ∧ f S ≤ S.card := by
    refine ⟨le_max_right _ _,max_le ?_ (by positivity)⟩
    have h : S.sum w ≤ (S.card:ℝ) := calc
      _ ≤ ∑ _i ∈ S, (1:ℝ) := sum_le_sum fun i hi => (prices i (sub hi)).2
      _ = _ := by simp
    linarith
  obtain ⟨a,b,_⟩ := stage4_polynomial_sandwich f k B kp
    (bounds B (Subset.rfl)).1 (bounds B (Subset.rfl)).2
  refine ⟨a,b,?_,?_⟩
  · intro S sub _
    refine (stage4_delta_card_bound f S (fun T ts => bounds T (ts.trans sub))).trans ?_
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by norm_num : (2:ℝ) ≤ 3) (S.card-1)
    have m := mul_le_mul_of_nonneg_left h (show 0 ≤ (S.card:ℝ) by positivity)
    linarith only [m,stage4_coefficient_base S.card,Nat.cast_nonneg (α := ℝ) S.card]
  · intro D hd
    obtain ⟨sub,dc⟩ := mem_powersetCard.mp hd
    have h := (stage4_top_coefficient_bound f D (fun S ss => bounds S (ss.trans sub))).trans
      (stage4_coefficient_base D.card)
    simpa only [dc] using h

end

end Erdos708
