import Erdos708.ProductLP
import Erdos708.FractionalRounding
import Erdos708.BooleanDivisibility

namespace Erdos708
open Finset

private theorem select_units (v : ℕ → ℕ) (k : ℕ) (S : Finset ℕ) :
    ∃ T ⊆ S, T.card ≤ k ∧ min k (∑ i ∈ S, v i) ≤ ∑ i ∈ T, v i := by
  induction k generalizing S with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    by_cases h : ∃ i ∈ S, 0 < v i
    · obtain ⟨i,hi,hv⟩ := h
      obtain ⟨T,sub,size,got⟩ := ih (S.erase i)
      have ni : i ∉ T := fun e => not_mem_erase i S (sub e)
      refine ⟨insert i T,insert_subset hi (sub.trans (erase_subset i S)),?_,?_⟩
      · rw [card_insert_of_not_mem ni]
        omega
      rw [sum_insert ni,← add_sum_erase _ v hi]
      omega
    · have zero : ∑ i ∈ S, v i = 0 := sum_eq_zero fun i hi =>
        Nat.eq_zero_of_not_pos (fun e => h ⟨i,hi,e⟩)
      exact ⟨∅,by simp [zero]⟩

/-- Repair an arbitrary selection using at most the total outstanding
valuation deficit. A point may contribute to more than one prime. -/
theorem tau_le_valuation_repair (A : Finset ℕ) (M s : ℕ) (B : Finset ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (sub : B ⊆ window s M) :
    tau A (window s M) ≤ B.card + ∑ p ∈ primesTo M,
      ((∑ a ∈ A, a.factorization p) - ∑ b ∈ B, b.factorization p) := by
  classical
  let I := window s M
  let P := primesTo M
  let v := fun p (b : ℕ) => b.factorization p
  let k := fun p => (A.sum (v p)) - B.sum (v p)
  have posA : ∀ a ∈ A, a ≠ 0 := fun a ha => (bounds a ha).1.ne'
  have posI (b : ℕ) (hb : b ∈ I) : b ≠ 0 := by
    have := (mem_Ioc.mp hb).1
    omega
  have full := admissible_of_covers posA posI (fun a ha => (bounds a ha).2)
    (whole_window_covers s bounds)
  have supply (p : ℕ) : A.sum (v p) ≤ I.sum (v p) := by
    have h := (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr posA)
      (prod_ne_zero_iff.mpr posI)).mpr full p
    rw [Nat.factorization_prod posA,Nat.factorization_prod posI,
      Finsupp.finset_sum_apply,Finsupp.finset_sum_apply] at h
    exact h
  choose T ht size get using fun p => select_units (v p) (k p) (I \ B)
  let C := B ∪ P.biUnion T
  have ci : C ⊆ I := union_subset sub (biUnion_subset.mpr fun p _ =>
    (ht p).trans sdiff_subset)
  have posC : ∀ c ∈ C, c ≠ 0 := fun c hc => posI c (ci hc)
  have div : Admissible A C := by
    apply (Nat.factorization_le_iff_dvd (prod_ne_zero_iff.mpr posA)
      (prod_ne_zero_iff.mpr posC)).mp
    intro p
    rw [Nat.factorization_prod posA,Nat.factorization_prod posC,
      Finsupp.finset_sum_apply,Finsupp.finset_sum_apply]
    change A.sum (v p) ≤ C.sum (v p)
    by_cases hp : p ∈ P
    · have enough := supply p
      rw [← sum_sdiff sub] at enough
      have got := get p
      change min (k p) ((I \ B).sum (v p)) ≤ (T p).sum (v p) at got
      have dis : Disjoint B (T p) := disjoint_left.mpr fun x xb xt => (mem_sdiff.mp (ht p xt)).2 xb
      have inc : B ∪ T p ⊆ C := union_subset_union Subset.rfl (subset_biUnion_of_mem T hp)
      refine le_trans ?_ (sum_le_sum_of_subset inc)
      rw [sum_union dis]
      dsimp only [k,v,I] at got enough ⊢
      omega
    · have zero (a : ℕ) (ha : a ∈ A) : v p a = 0 := by
        by_cases pp : p.Prime
        · have gt : M < p := lt_of_not_ge fun h =>
            hp (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),pp⟩)
          exact Nat.factorization_eq_zero_of_lt ((bounds a ha).2.trans_lt gt)
        · exact Nat.factorization_eq_zero_of_non_prime _ pp
      rw [sum_eq_zero zero]
      exact Nat.zero_le _
  have cheap : tau A I ≤ C.card :=
    Nat.sInf_le (show C.card ∈ sizes I (Admissible A) from ⟨C,ci,div,rfl⟩)
  exact cheap.trans ((card_union_le _ _).trans (Nat.add_le_add_left
    (card_biUnion_le.trans (sum_le_sum fun p _ => size p)) _))


/-- The LP sandwich from the density report. Sparsify the selection,
round up, then spend the slack on missing valuations. -/
theorem product_lp_sandwich (A : Finset ℕ) (M s : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    weightedOptimum A (window s M) (primesTo M) ≤ (tau A (window s M) : ℝ) ∧
    (tau A (window s M) : ℝ) ≤ weightedOptimum A (window s M) (primesTo M) +
      (primesTo M).card := by
  classical
  refine ⟨weightedOptimum_le_tau _ _ _ _ bounds,?_⟩
  let I := window s M
  let P := primesTo M
  obtain ⟨x,box,eq⟩ := (product_lp_duality A I P).2.1
  let coeff := fun (b : I) (p : P) => (b.val.factorization p.val : ℝ)
  obtain ⟨Y,rows,cost⟩ := round_nonnegative_box coeff
    (fun p => ∑ b : I, x b.val*coeff b p) (fun b => x b.val)
    (fun _ _ => Nat.cast_nonneg _) (fun b => box b.val b.property) (fun _ => le_rfl)
  let B := Y.image (fun b : I => b.val)
  have sub : B ⊆ I := by
    intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact i.property
  have cb : (B.card : ℝ) ≤ (∑ b ∈ I, x b) + P.card := by
    rw [show B.card = Y.card from card_image_of_injective _ Subtype.val_injective]
    simpa only [Fintype.card_coe,sum_coe_sort] using cost
  let k := fun p => (∑ a ∈ A, a.factorization p) - ∑ b ∈ B, b.factorization p
  have slack (p : ℕ) (hp : p ∈ P) : (k p : ℝ) ≤ max (valuationDeficit A I x p) 0 := by
    have inc : (∑ b ∈ I, x b*(b.factorization p : ℝ)) ≤
        ∑ b ∈ B, (b.factorization p : ℝ) := by
      dsimp only [B]
      rw [sum_image (fun _ _ _ _ e => Subtype.ext e)]
      rw [← sum_coe_sort I (fun b => x b*(b.factorization p : ℝ))]
      exact rows ⟨p,hp⟩
    by_cases h : (∑ b ∈ B, b.factorization p) ≤ ∑ a ∈ A, a.factorization p
    · refine le_trans ?_ (le_max_left _ _)
      dsimp only [k,valuationDeficit]
      rw [Nat.cast_sub h,Nat.cast_sum,Nat.cast_sum]
      exact sub_le_sub_left inc _
    · have zero : k p = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h)
      rw [zero,Nat.cast_zero]
      exact le_max_right _ _
  have repair : (tau A I : ℝ) ≤ B.card + ∑ p ∈ P, (k p : ℝ) := by
    exact_mod_cast tau_le_valuation_repair A M s B bounds sub
  change (tau A I : ℝ) ≤ weightedOptimum A I P + P.card
  rw [← eq,productLPCost,add_right_comm]
  exact repair.trans (add_le_add cb (sum_le_sum slack))

end Erdos708
