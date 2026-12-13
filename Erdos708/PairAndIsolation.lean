import Erdos708.FiniteCompensation
import Erdos708.LowMomentCompletion

namespace Erdos708
open Finset

-- Each pair is an expanded edge of the upper union sieve.
noncomputable section
def pairTax (w : ℕ → ℝ) (e : ℕ × ℕ) : ℝ :=
  min (w e.1*w e.2) ((1-w e.1)*(1-w e.2))

theorem pair_correction_target (B : Finset ℕ) (E : Finset (ℕ × ℕ))
    (w : ℕ → ℝ) (G₀ : ℝ)
    (price : ∀ i ∈ B, 0 ≤ w i ∧ w i ≤ 1)
    (edges : ∀ e ∈ E, e.1 ∈ B ∧ e.2 ∈ B ∧ e.1 ≠ e.2)
    (unionBound : G₀ ≤ ∑ e ∈ E, w e.1*w e.2)
    (errorBound : G₀ - max (B.sum w-1) 0 ≤
      min (B.sum w) 1-1 + ∏ i ∈ B, (1-w i)) :
    G₀ - ∑ e ∈ E, pairTax w e ≤ max (B.sum w-1) 0 := by
  have taxNonneg (e : ℕ × ℕ) (he : e ∈ E) : 0 ≤ pairTax w e := by
    obtain ⟨hi,hj,_⟩ := edges e he
    exact le_min (mul_nonneg (price _ hi).1 (price _ hj).1)
      (mul_nonneg (sub_nonneg.mpr (price _ hi).2) (sub_nonneg.mpr (price _ hj).2))
  by_cases heavy : ∃ e ∈ E, 1 ≤ w e.1+w e.2
  · obtain ⟨e,he,hw⟩ := heavy
    obtain ⟨hi,hj,ne⟩ := edges e he
    let T : Finset ℕ := {e.1,e.2}
    have sub : T ⊆ B := insert_subset hi (singleton_subset_iff.mpr hj)
    have part : (∏ i ∈ B \ T, (1-w i)) ≤ 1 :=
      prod_le_one (fun i h => sub_nonneg.mpr (price i (mem_sdiff.mp h).1).2)
        (fun i h => sub_le_self _ (price i (mem_sdiff.mp h).1).1)
    have n : 0 ≤ ∏ i ∈ T, (1-w i) :=
      prod_nonneg fun i h => sub_nonneg.mpr (price i (sub h)).2
    have prodBound : (∏ i ∈ B, (1-w i)) ≤ (1-w e.1)*(1-w e.2) := by
      calc
        _ = (∏ i ∈ B \ T, (1-w i)) * (∏ i ∈ T, (1-w i)) := (prod_sdiff sub).symm
        _ ≤ 1 * (∏ i ∈ T, (1-w i)) := mul_le_mul_of_nonneg_right part n
        _ = _ := by simp [T,ne]
    have jt : pairTax w e = (1-w e.1)*(1-w e.2) := by
      unfold pairTax
      apply min_eq_right
      nlinarith
    have lb := single_le_sum taxNonneg he
    rw [jt] at lb
    linarith only [errorBound,prodBound,lb,min_le_right (B.sum w) (1:ℝ)]
  · have eq : (∑ e ∈ E, pairTax w e) = ∑ e ∈ E, w e.1*w e.2 := by
      apply sum_congr rfl
      intro e he
      have h : w e.1+w e.2 < 1 := lt_of_not_ge (fun h => heavy ⟨e,he,h⟩)
      unfold pairTax
      apply min_eq_left
      nlinarith
    rw [eq]
    exact (sub_nonpos.mpr unionBound).trans (le_max_right _ _)

theorem isolated_mask_decomposition (B S : Finset ℕ) (a : Finset ℕ → ℝ)
    (sub : S ⊆ B)
    (noCross : ∀ D ⊆ B, 2 ≤ D.card → a D ≠ 0 → D ⊆ B \ S) :
    booleanValue a B = booleanValue a (B \ S) + ∑ i ∈ S, a {i} := by
  classical
  let C := B \ S
  let T := S.image (fun i => ({i}:Finset ℕ))
  have ct : C.powerset ⊆ B.powerset := fun D h =>
    mem_powerset.mpr ((mem_powerset.mp h).trans sdiff_subset)
  have st : T ⊆ B.powerset := by
    intro D h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (singleton_subset_iff.mpr (sub hi))
  have dis : Disjoint C.powerset T := by
    apply disjoint_left.mpr
    intro D hc ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    have m : i ∈ C := mem_powerset.mp hc (mem_singleton_self i)
    exact (mem_sdiff.mp m).2 hi
  have e : (∑ D ∈ C.powerset ∪ T, a D) = booleanValue a B := by
    unfold booleanValue
    refine sum_subset (union_subset ct st) ?_
    intro D hD hnot
    by_contra nz
    have b := mem_powerset.mp hD
    have hC : ¬ D ⊆ C := fun h => hnot (mem_union_left _ (mem_powerset.mpr h))
    by_cases big : 2 ≤ D.card
    · exact hC (noCross D b big nz)
    have ne : D.Nonempty := by
      by_contra h
      exact hC (by rw [not_nonempty_iff_eq_empty.mp h]; exact empty_subset _)
    have card : D.card = 1 := by
      have h := card_pos.mpr ne
      omega
    obtain ⟨i,rfl⟩ := card_eq_one.mp card
    have ib : i ∈ B := b (mem_singleton_self i)
    have is : i ∈ S := by
      by_contra h
      exact hC (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨ib,h⟩))
    exact hnot (mem_union_right _ (mem_image.mpr ⟨i,is,rfl⟩))
  rw [← e,sum_union dis]
  unfold booleanValue T
  rw [sum_image (by intro i _ j _ h; simpa using h)]

theorem isolation_repair_target (B S : Finset ℕ) (a : Finset ℕ → ℝ)
    (N : ℕ → Finset ℕ) (A : ℕ → Finset ℕ → ℝ) (γ : ℕ → ℝ)
    (U : Finset ℕ → ℝ)
    (sub : S ⊆ B) (iso : ∀ i ∈ B, i ∈ S ↔ B ∩ N i = ∅)
    (noCross : ∀ D ⊆ B, 2 ≤ D.card → a D ≠ 0 → D ⊆ B \ S)
    (upper : ∀ D ⊆ B, booleanValue a D ≤ U D)
    (mono : ∀ D ⊆ B, U D ≤ U B)
    (zero : ∀ i ∈ B, A i ∅ = 0)
    (sieve : ∀ i ∈ B, (B ∩ N i).Nonempty → 1 ≤ A i (B ∩ N i))
    (gain : ∀ i ∈ B, 0 ≤ γ i ∧ γ i ≤ -a {i}) :
    booleanValue a B + (∑ i ∈ B, γ i*(1-A i (B ∩ N i))) ≤ U B := by
  have split : booleanValue a B = booleanValue a (B \ S) + ∑ i ∈ S, a {i} :=
    isolated_mask_decomposition B S a sub noCross
  have charge : (∑ i ∈ B, γ i*(1-A i (B ∩ N i))) ≤ ∑ i ∈ S, γ i := by
    have h : (∑ i ∈ B, γ i*(1-A i (B ∩ N i))) ≤
        ∑ i ∈ B, if i ∈ S then γ i else 0 := by
      apply sum_le_sum
      intro i hi
      by_cases hs : i ∈ S
      · rw [if_pos hs,(iso i hi).mp hs,zero i hi]
        ring_nf
        exact le_rfl
      · rw [if_neg hs]
        have ne : (B ∩ N i).Nonempty := by
          by_contra hn
          exact hs ((iso i hi).mpr (not_nonempty_iff_eq_empty.mp hn))
        exact mul_nonpos_of_nonneg_of_nonpos (gain i hi).1
          (sub_nonpos.mpr (sieve i hi ne))
    have e : B.filter (· ∈ S) = S := by
      ext i
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨sub h,h⟩⟩
    rw [← sum_filter,e] at h
    exact h
  have g : (∑ i ∈ S, a {i}) + (∑ i ∈ S, γ i) ≤ 0 := by
    rw [← sum_add_distrib]
    exact sum_nonpos fun i hi => by linarith [(gain i (sub hi)).2]
  have u := (upper (B \ S) sdiff_subset).trans (mono (B \ S) sdiff_subset)
  rw [split]
  linarith only [charge,g,u]

theorem canonical_cap_equality (A J : Finset ℕ) (X : ℕ → ℝ) (sub : A ⊆ J) :
    objective A J X = A.card ↔
      (∀ a ∈ A, 1 ≤ X a) ∧ (∀ b ∈ J \ A, X b ≤ 1) := by
  rw [canonical_objective_cap A J X sub]
  have pos (a : ℕ) : 0 ≤ 1-min (X a) 1 := sub_nonneg.mpr (min_le_right _ _)
  have z₁ : (∑ a ∈ A, (1-min (X a) 1)) = (A.card:ℝ) - ∑ a ∈ A, min (X a) 1 := by
    rw [sum_sub_distrib]
    simp
  have n₁ : 0 ≤ ∑ a ∈ A, (1-min (X a) 1) := sum_nonneg fun a _ => pos a
  have n₂ : 0 ≤ ∑ b ∈ J \ A, max (X b-1) 0 := sum_nonneg fun _ _ => le_max_right _ _
  constructor
  · intro eq
    constructor
    · intro a ha
      have bd := single_le_sum (fun a _ => pos a) ha
      have mn := min_le_left (X a) (1:ℝ)
      linarith only [eq,z₁,n₂,bd,mn]
    · intro b hb
      have bd := single_le_sum (f := fun b => max (X b-1) 0)
        (fun _ _ => le_max_right _ _) hb
      linarith only [eq,z₁,n₁,bd,le_max_left (X b-1) (0:ℝ)]
  · rintro ⟨lower,upper⟩
    have e₁ : (∑ a ∈ A, min (X a) 1) = (A.card:ℝ) := by
      calc
        _ = ∑ _a ∈ A, (1:ℝ) := sum_congr rfl fun a ha => min_eq_right (lower a ha)
        _ = _ := by simp
    have e₂ : (∑ b ∈ J \ A, max (X b-1) 0) = 0 :=
      sum_eq_zero fun b hb => max_eq_right (sub_nonpos.mpr (upper b hb))
    rw [e₁,e₂,sub_zero]

end
end Erdos708
