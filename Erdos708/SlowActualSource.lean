import Erdos708.SlowActualReserve

namespace Erdos708
open Finset
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§§2–3. Apply the checked capped entropy and the two source-price estimates
to the actual small-prime profile. No target rows are discarded.
-/

private theorem slow_actual_profile_product (U a : ℕ) (ap : 0 < a) :
    slowActualProfile U a = ∏ p ∈ primesTo U, p^a.factorization p := by
  let h := slowActualProfile U a
  obtain ⟨hp,hd,smooth,clean⟩ := slowActualProfile_spec U a ap
  have qp : a/h ≠ 0 := by
    intro zero
    have eq := Nat.div_mul_cancel hd
    rw [zero,zero_mul] at eq
    exact ap.ne' eq.symm
  have val (p : ℕ) (pu : p ∈ primesTo U) : h.factorization p = a.factorization p := by
    have pp : p.Prime := (mem_filter.mp pu).2
    have zero : (a/h).factorization p = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (clean p pu)
    have eq := Nat.factorization_mul qp hp.ne'
    rw [Nat.div_mul_cancel hd] at eq
    rw [eq,Finsupp.add_apply,zero,zero_add]
  have sub : h.primeFactors ⊆ primesTo U := by
    intro p pm
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp pm
    exact smooth p pp pd
  calc
    h = ∏ p ∈ primesTo U, p^h.factorization p := by
      symm
      refine Eq.trans ?_ (Nat.factorization_prod_pow_eq_self hp.ne')
      symm
      apply prod_subset sub
      intro p pu pm
      have nd : ¬p ∣ h := fun pd => pm (Nat.mem_primeFactors.mpr
        ⟨(mem_filter.mp pu).2,pd,hp.ne'⟩)
      simp only [Nat.factorization_eq_zero_of_not_dvd nd,pow_zero]
    _ = _ := prod_congr rfl (fun p pu => by rw [val p pu])

/-- §§2–3: the actual retained source has squarefree external factors and
small smooth profile, and its deleted full capped price satisfies exactly
the sum of the two estimates in the written proof. -/
theorem slow_actual_source_retention
    (s M U : ℕ) (A : Finset ℕ) (z : ℕ → ℝ)
    (mp : 0 < M) (up : 0 < U) (vl : 20 ≤ Real.log (U:ℝ))
    (src : A ⊆ window 0 M) (half : 2*A.card ≤ M) (ne : A.Nonempty)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (good : 0 ≤ objective A (window s M) (slowActualLoad M z)) :
    let profile := slowActualProfile U
    let Z := slowActualLoad M z
    let D := A.filter (fun a => (profile a)^2 ≤ M ∧
      ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
    let L := Real.log (M:ℝ)/(2*Real.log (U:ℝ))
    (∑ a ∈ A\D, Z a) ≤
      (M:ℝ)/U*(Real.exp 1*8+Real.log (U:ℝ)+1)+
        (M:ℝ)*Real.exp (8*Real.exp 1-L)*(L+1) ∧
    (∀ a ∈ D, (profile a)^2 ≤ M ∧
      ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) ∧
    (∑ b ∈ window s M, max (Z b-1) 0) ≤
      (A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card)) := by
  classical
  intro profile Z D L
  let w := fun (p j : ℕ) => min (z p*(j:ℝ)) 1
  let X := A.filter (fun a => ∃ p ∈ primesTo M, U < p ∧ p^2 ∣ a)
  let H := A.filter (fun a => M < (profile a)^2)
  have pr (p : ℕ) (pm : p ∈ primesTo M) : p.Prime := (mem_filter.mp pm).2
  have size : (primesTo M).card ≤ M := by
    have sub : primesTo M ⊆ Icc 1 M := by
      intro p pm
      exact mem_Icc.mpr ⟨(pr p pm).pos,
        Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp pm).1)⟩
    simpa using card_le_card sub
  have zero (p : ℕ) (_pm : p ∈ primesTo M) : w p 0 = 0 := by simp [w]
  have mono (p : ℕ) (pm : p ∈ primesTo M) : Monotone (w p) := by
    intro i j ij
    exact min_le_min (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ij) (price p pm).1) le_rfl
  have cap (p : ℕ) (_pm : p ∈ primesTo M) (j : ℕ) : w p j ≤ 1 := min_le_right _ _
  have nonneg (a : ℕ) : 0 ≤ Z a := by
    change 0 ≤ ∑ p ∈ primesTo M, min (z p*(a.factorization p:ℝ)) 1
    exact sum_nonneg fun p pm => le_min
      (mul_nonneg (price p pm).1 (Nat.cast_nonneg _)) zero_le_one
  have square := slow_external_square_price M U s A (primesTo M) w
    up mp pr size zero mono cap src half good
  have smooth := slow_large_smooth_price M U s A (primesTo M) w
    up mp vl pr size zero mono cap src half good
  have identity : H = A.filter (fun a => M < (∏ p ∈ primesTo U, p^a.factorization p)^2) := by
    ext a
    simp only [H,mem_filter]
    apply and_congr_right
    intro aa
    rw [← slow_actual_profile_product U a (mem_Ioc.mp (src aa)).1]
  change (∑ a ∈ X, Z a) ≤ _ at square
  change (∑ a ∈ A.filter (fun a => M < (∏ p ∈ primesTo U, p^a.factorization p)^2), Z a) ≤ _ at smooth
  rw [← identity] at smooth
  have deleted : A\D ⊆ X∪H := by
    intro a am
    obtain ⟨aa,ad⟩ := mem_sdiff.mp am
    by_cases small : (profile a)^2 ≤ M
    · apply mem_union_left
      apply mem_filter.mpr
      refine ⟨aa,?_⟩
      by_contra no
      apply ad
      apply mem_filter.mpr
      refine ⟨aa,small,?_⟩
      intro p pm pu psq
      exact no ⟨p,pm,pu,psq⟩
    · exact mem_union_right _ (mem_filter.mpr ⟨aa,lt_of_not_ge small⟩)
  have union : (∑ a ∈ X∪H, Z a) ≤ (∑ a ∈ X, Z a)+(∑ a ∈ H, Z a) := by
    have eq := sum_union_inter (s₁:=X) (s₂:=H) (f:=Z)
    have pos : 0 ≤ ∑ a ∈ X∩H, Z a := sum_nonneg fun a _ => nonneg a
    linarith only [eq,pos]
  refine ⟨(sum_le_sum_of_subset_of_nonneg deleted (fun a _ _ => nonneg a)).trans
    (union.trans (add_le_add square smooth)),?_,?_⟩
  · exact fun a am => (mem_filter.mp am).2
  · exact slow_entropy_penalty_budget M M s A (primesTo M) w mp le_rfl
      pr size zero mono cap src half ne good

end
end Erdos708
