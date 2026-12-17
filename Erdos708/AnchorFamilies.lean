import Erdos708.ArithmeticMoments

namespace Erdos708
open Finset

/-- The support lower bound from the first and second incidence
moments of a finite family of banks. -/
theorem family_union_second_moment {ι β : Type*} [DecidableEq β]
    (F : Finset ι) (C : ι → Finset β) :
    (∑ d ∈ F, ((C d).card : ℝ))^2 ≤
      ((F.biUnion C).card : ℝ)*(∑ d ∈ F, ∑ e ∈ F, ((C d ∩ C e).card : ℝ)) := by
  classical
  let V := F.biUnion C
  let hit := fun d b => if b ∈ C d then (1 : ℝ) else 0
  let m := fun b => ∑ d ∈ F, hit d b
  have restr (D : Finset β) (h : D ⊆ V) :
      (∑ b ∈ V, if b ∈ D then (1 : ℝ) else 0) = D.card := by
    rw [sum_boole, filter_mem_eq_inter,inter_eq_right.mpr h]
  have first : (∑ b ∈ V, m b) = ∑ d ∈ F, ((C d).card : ℝ) := by
    dsimp [m,hit]
    rw [sum_comm]
    exact sum_congr rfl (fun d hd => restr (C d) (subset_biUnion_of_mem C hd))
  have second : (∑ b ∈ V, (m b)^2) = ∑ d ∈ F, ∑ e ∈ F, ((C d ∩ C e).card : ℝ) := by
    simp only [m,pow_two]
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    rw [sum_comm]
    apply sum_congr rfl
    intro e he
    have eq (b : β) : hit d b * hit e b = if b ∈ C d ∩ C e then 1 else 0 := by
      by_cases l : b ∈ C d <;> by_cases r : b ∈ C e <;> simp [hit,l,r]
    simp_rw [eq]
    exact restr _ (inter_subset_left.trans (subset_biUnion_of_mem C hd))
  have cauchy := sum_mul_sq_le_sq_mul_sq V m (fun _ => (1 : ℝ))
  simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at cauchy
  rw [first,second] at cauchy
  simpa only [mul_comm] using cauchy

private theorem lcm_prime_products (D E : Finset ℕ) (primes : ∀ p ∈ D ∪ E, p.Prime) :
    (D.prod id).lcm (E.prod id) = (D ∪ E).prod id := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (prod_dvd_prod_of_subset D (D ∪ E) id subset_union_left)
      (prod_dvd_prod_of_subset E (D ∪ E) id subset_union_right)
  · apply prod_primes_dvd _ (fun p hp => (primes p hp).prime)
    intro p hp
    rcases mem_union.mp hp with hd | he
    · exact (dvd_prod_of_mem id hd).trans (Nat.dvd_lcm_left _ _)
    · exact (dvd_prod_of_mem id he).trans (Nat.dvd_lcm_right _ _)

/-- Reciprocal lcm sum for squarefree anchor families. The power of two
is charged to choices of intersection with the fixed anchor. -/
theorem anchor_reciprocal_lcm_sum (P D : Finset ℕ) (F : Finset (Finset ℕ))
    (primes : ∀ p ∈ P, p.Prime) (base : D ⊆ P) (support : ∀ E ∈ F, E ⊆ P) :
    (∑ E ∈ F, 1/(((D.prod id).lcm (E.prod id) : ℕ) : ℝ)) ≤
      (2 : ℝ)^D.card*Real.exp (∑ p ∈ P, (1 : ℝ)/p)/(D.prod id : ℕ) := by
  classical
  let f := fun E : Finset ℕ => (E ∩ D,E \ D)
  let T := D.powerset ×ˢ (P \ D).powerset
  let w := fun a : Finset ℕ × Finset ℕ => 1/(((D.prod id)*(a.2.prod id) : ℕ) : ℝ)
  have inc : F.image f ⊆ T := by
    intro a ha
    obtain ⟨E,hE,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_powerset.mpr (fun p hp => mem_sdiff.mpr ⟨support E hE (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩)⟩
  have decomp (E : Finset ℕ) : (f E).1 ∪ (f E).2 = E := by
    ext p
    simp [f]
    tauto
  have injective : Set.InjOn f (↑F : Set (Finset ℕ)) := by
    intro E _ E' _ eq
    have h := congrArg (fun a : Finset ℕ × Finset ℕ => a.1 ∪ a.2) eq
    simpa [decomp] using h
  have eq (E : Finset ℕ) (hE : E ∈ F) :
      1/(((D.prod id).lcm (E.prod id) : ℕ) : ℝ) = w (f E) := by
    rw [lcm_prime_products D E (fun p hp =>
      primes p ((union_subset base (support E hE)) hp))]
    have separate : Disjoint D (E \ D) := disjoint_sdiff
    rw [← union_sdiff_self_eq_union,prod_union separate]
  have summation : (∑ E ∈ F, 1/(((D.prod id).lcm (E.prod id) : ℕ) : ℝ)) =
      ∑ a ∈ F.image f, w a := by
    rw [sum_image (fun _ h _ h' eq' => injective h h' eq')]
    exact sum_congr rfl eq
  rw [summation]
  refine (sum_le_sum_of_subset_of_nonneg inc (fun a _ _ => by dsimp [w]; positivity)).trans ?_
  have e := subproduct_reciprocal_weight_le (P \ D) 1 zero_le_one
  have mass : (∑ p ∈ P \ D, (1 : ℝ)/p) ≤ ∑ p ∈ P, (1 : ℝ)/p :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
  simp only [T,sum_product,w]
  have prodSum : (∑ E ∈ (P \ D).powerset, 1/(((D.prod id)*(E.prod id) : ℕ) : ℝ)) =
      (∑ E ∈ (P \ D).powerset, (1 : ℝ)/((E.prod id : ℕ) : ℝ))/((D.prod id : ℕ) : ℝ) := by
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev,← mul_assoc,one_mul,← sum_mul]
  simp_rw [prodSum]
  simp only [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [one_pow,one_mul] using e.trans (Real.exp_le_exp.mpr (by simpa using mass))

/-- The finite family transfer bound with the actual short-pair sum.
The hypotheses supply the single-bank lower estimates and the
long-pair sieve estimates for the chosen profile. -/
theorem anchor_family_transfer_of_bank_bounds {β : Type*} [DecidableEq β]
    (P : Finset ℕ) (F : Finset (Finset ℕ)) (C : Finset ℕ → Finset β)
    (long : Finset ℕ → Finset ℕ → Prop) [DecidableRel long]
    (primes : ∀ p ∈ P, p.Prime) (support : ∀ D ∈ F, D ⊆ P)
    (R : ℕ) (rank : ∀ D ∈ F, D.card ≤ R)
    (H K c : ℝ) (h0 : 0 ≤ H) (k0 : 0 ≤ K) (c0 : 0 ≤ c)
    (oneBank : ∀ D ∈ F, c*(H/(D.prod id : ℕ)) ≤ (C D).card)
    (longPair : ∀ D ∈ F, ∀ E ∈ F, long D E →
      ((C D ∩ C E).card : ℝ) ≤ K*H/(((D.prod id).lcm (E.prod id) : ℕ) : ℝ)) :
    let S := H*∑ D ∈ F, (1 : ℝ)/((D.prod id : ℕ) : ℝ)
    let err := ∑ D ∈ F, ∑ E ∈ F.filter (fun E => ¬long D E), ((C D ∩ C E).card : ℝ)
    (c*S)^2 ≤ ((F.biUnion C).card : ℝ)*
      (K*(2 : ℝ)^R*Real.exp (∑ p ∈ P, (1 : ℝ)/p)*S+err) := by
  classical
  dsimp only
  let S := H*∑ D ∈ F, (1 : ℝ)/((D.prod id : ℕ) : ℝ)
  let μ := ∑ p ∈ P, (1 : ℝ)/p
  let err := ∑ D ∈ F, ∑ E ∈ F.filter (fun E => ¬long D E), ((C D ∩ C E).card : ℝ)
  have s0 : 0 ≤ S := mul_nonneg h0 (sum_nonneg fun _ _ => by positivity)
  have low : c*S ≤ ∑ D ∈ F, ((C D).card : ℝ) := by
    dsimp [S]
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun D hd => by simpa [div_eq_mul_inv, mul_assoc] using oneBank D hd
  have bound (D : Finset ℕ) (hd : D ∈ F) :
      (∑ E ∈ F, ((C D ∩ C E).card : ℝ)) ≤
      K*(2 : ℝ)^R*Real.exp μ*(H/(D.prod id : ℕ))+
        ∑ E ∈ F.filter (fun E => ¬long D E), ((C D ∩ C E).card : ℝ) := by
    rw [← sum_filter_add_sum_filter_not F (long D)]
    apply add_le_add_right
    have short : (F.filter (long D)) ⊆ F := filter_subset _ _
    have pair := sum_le_sum (fun E (he : E ∈ F.filter (long D)) =>
      longPair D hd E (mem_filter.mp he).1 (mem_filter.mp he).2)
    have inter : (∑ E ∈ F.filter (long D),
        K*H/(((D.prod id).lcm (E.prod id) : ℕ) : ℝ)) ≤
        K*H * ∑ E ∈ F, 1/(((D.prod id).lcm (E.prod id) : ℕ) : ℝ) := by
      have e := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg short (fun _ _ _ => by positivity :
          ∀ E ∈ F, E ∉ F.filter (long D) → 0 ≤
            (1 : ℝ)/(((D.prod id).lcm (E.prod id) : ℕ) : ℝ))) (mul_nonneg k0 h0)
      simpa only [div_eq_mul_inv,one_mul,mul_sum] using e
    refine pair.trans (inter.trans ?_)
    have ar := anchor_reciprocal_lcm_sum P D F primes (support D hd) support
    have mul := mul_le_mul_of_nonneg_left ar (mul_nonneg k0 h0)
    refine mul.trans ?_
    rw [show K*(2 : ℝ)^R*Real.exp μ*(H/(D.prod id : ℕ)) =
      K*H*((2 : ℝ)^R*Real.exp μ/(D.prod id : ℕ)) by ring]
    gcongr <;> norm_num
    exact rank D hd
  have all := sum_le_sum bound
  simp only [sum_add_distrib,← mul_sum] at all
  have total : (∑ D ∈ F, ∑ E ∈ F, ((C D ∩ C E).card : ℝ)) ≤
      K*(2 : ℝ)^R*Real.exp μ*S+err := by
    convert all using 1
    dsimp [S,err]
    congr 2
    simp [div_eq_mul_inv, mul_sum]
  exact ((pow_le_pow_left₀ (mul_nonneg c0 s0) low 2).trans
    (family_union_second_moment F C)).trans
    (mul_le_mul_of_nonneg_left total (Nat.cast_nonneg _))

end Erdos708
