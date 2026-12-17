import Erdos708.ValuationMoments
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Erdos708
open Finset

/-- A Chebyshev bound for primes in a prescribed upper interval,
from Mathlib's primorial estimate. -/
theorem large_prime_count_log_le (P : Finset ℕ) (Z N : ℕ) (z : 1 < Z)
    (primes : ∀ p ∈ P, p.Prime) (band : ∀ p ∈ P, Z ≤ p ∧ p ≤ N) :
    (P.card : ℝ)*Real.log Z ≤ (N : ℝ)*Real.log 4 := by
  classical
  let Q := (range (N+1)).filter Nat.Prime
  have sub : P ⊆ Q := fun p hp => mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (band p hp).2),primes p hp⟩
  have lower : Z^P.card ≤ P.prod id := by
    rw [← prod_const]
    exact prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (band p hp).1)
  have upper : P.prod id ≤ primorial N := by
    exact prod_le_prod_of_subset_of_one_le' sub (fun p hp _ => (mem_filter.mp hp).2.pos)
  have all := lower.trans (upper.trans (primorial_le_4_pow N))
  have allR : (Z : ℝ)^P.card ≤ (4 : ℝ)^N := by exact_mod_cast all
  have zR : (1 : ℝ) < Z := by exact_mod_cast z
  have logs := Real.log_le_log (pow_pos (zero_lt_one.trans zR) _) allR
  simpa only [Real.log_pow] using logs

/-- Reciprocal weights of all subproducts have the Euler-product bound. -/
theorem subproduct_reciprocal_weight_le (P : Finset ℕ) (C : ℝ)
    (c : 0 ≤ C) :
    (∑ D ∈ P.powerset, C^D.card / ((D.prod id : ℕ) : ℝ)) ≤
      Real.exp (C*∑ p ∈ P, (1 : ℝ)/p) := by
  classical
  have eq (D : Finset ℕ) : C^D.card / ((D.prod id : ℕ) : ℝ) = ∏ p ∈ D, C/(p : ℝ) := by
    rw [prod_div_distrib,prod_const]
    push_cast
    rfl
  simp_rw [eq]
  have product := prod_add (fun p : ℕ => C/(p : ℝ)) (fun _ => (1 : ℝ)) P
  simp only [prod_const_one,mul_one] at product
  rw [← product, mul_sum, Real.exp_sum]
  apply prod_le_prod
  · intro p hp
    positivity
  · intro p hp
    simpa [div_eq_mul_inv] using Real.add_one_le_exp (C/(p : ℝ))

/-- Weighted count of the nonempty feasible monomials in the arithmetic
transfer lemma. Marking a prime reduces the count to a primorial bound
and a reciprocal Euler product. -/
theorem feasible_monomial_weight_le (P : Finset ℕ) (Z N : ℕ) (z : 1 < Z) (C : ℝ)
    (c : 0 ≤ C) (primes : ∀ p ∈ P, p.Prime) (lower : ∀ p ∈ P, Z ≤ p) :
    (∑ D ∈ P.powerset.filter (fun D => D.Nonempty ∧ D.prod id ≤ N), C^D.card) ≤
      C*((N : ℝ)*Real.log 4/Real.log Z)*Real.exp (C*∑ p ∈ P, (1 : ℝ)/p) := by
  classical
  let S := P.powerset.filter (fun D => D.Nonempty ∧ D.prod id ≤ N)
  let T := fun E : Finset ℕ => P.filter (fun p => p ≤ N/(E.prod id))
  let W := P.powerset.sigma T
  let mark := fun D : Finset ℕ => if h : D.Nonempty then D.max' h else 0
  let splitD := fun D => (⟨D.erase (mark D),mark D⟩ : Σ _ : Finset ℕ, ℕ)
  let wt := fun a : Σ _ : Finset ℕ, ℕ => C*C^a.1.card
  have zR : (1 : ℝ) < Z := by exact_mod_cast z
  have lp := Real.log_pos zR
  have chosen (D : Finset ℕ) (h : D ∈ S) : mark D ∈ D := by
    have ne := (mem_filter.mp h).2.1
    simp only [mark,dif_pos ne]
    exact max'_mem D ne
  have into : S.image splitD ⊆ W := by
    intro a ha
    obtain ⟨D,hD,rfl⟩ := mem_image.mp ha
    obtain ⟨inc,_,cap⟩ := mem_filter.mp hD
    have pP := mem_powerset.mp inc (chosen D hD)
    have sub := (erase_subset (mark D) D).trans (mem_powerset.mp inc)
    have pos : 0 < (D.erase (mark D)).prod id :=
      prod_pos fun p hp => (primes p (sub hp)).pos
    refine mem_sigma.mpr ⟨mem_powerset.mpr sub,mem_filter.mpr ⟨pP,?_⟩⟩
    change mark D ≤ N/(D.erase (mark D)).prod id
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [mul_comm]
    exact le_trans (le_of_eq (prod_erase_mul D id (chosen D hD))) cap
  have inj : Set.InjOn splitD (↑S : Set (Finset ℕ)) := by
    intro D hD E hE eq
    have same := congrArg (fun a : Σ _ : Finset ℕ, ℕ => insert a.2 a.1) eq
    simpa only [splitD,insert_erase (chosen D hD),insert_erase (chosen E hE)] using same
  have sumImage : (∑ D ∈ S, C^D.card) = ∑ a ∈ S.image splitD, wt a := by
    rw [sum_image (fun _ hu _ hv h => inj hu hv h)]
    apply sum_congr rfl
    intro D hD
    have e := card_erase_add_one (chosen D hD)
    change C^D.card = C*C^(D.erase (mark D)).card
    rw [← e,pow_succ,mul_comm]
  let K := C*((N : ℝ)*Real.log 4/Real.log Z)
  have kn : 0 ≤ K := by
    exact mul_nonneg c (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) lp.le)
  rw [sumImage]
  refine (sum_le_sum_of_subset_of_nonneg into (fun a _ _ => mul_nonneg c (pow_nonneg c _))).trans ?_
  rw [sum_sigma]
  calc
    _ ≤ ∑ E ∈ P.powerset, K*(C^E.card/((E.prod id : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro E hE
      have pos : 0 < E.prod id := prod_pos fun p hp => (primes p (mem_powerset.mp hE hp)).pos
      have posR : (0 : ℝ) < (E.prod id : ℕ) := by exact_mod_cast pos
      have count := large_prime_count_log_le (T E) Z (N/(E.prod id)) z
        (fun p hp => primes p (mem_filter.mp hp).1)
        (fun p hp => ⟨lower p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
      have rat : ((N/E.prod id : ℕ) : ℝ) ≤ (N : ℝ)/((E.prod id : ℕ) : ℝ) := by
        apply (le_div_iff₀ posR).mpr
        exact_mod_cast Nat.div_mul_le_self N (E.prod id)
      have cl : ((T E).card : ℝ) ≤ ((N : ℝ)/((E.prod id : ℕ) : ℝ))*Real.log 4/Real.log Z := by
        apply (le_div_iff₀ lp).mpr
        exact count.trans (mul_le_mul_of_nonneg_right rat (Real.log_nonneg (by norm_num)))
      simp only [wt,sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right cl (mul_nonneg c (pow_nonneg c _))).trans_eq ?_
      dsimp [K]
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (subproduct_reciprocal_weight_le P C c) kn


/-- The reciprocal functional of a feasible polynomial and its
canonical arithmetic expectation differ by a uniform Chebyshev error.
The constant term cancels exactly. -/
theorem arithmetic_moment_transfer (P : Finset ℕ) (Z N : ℕ) (z : 1 < Z) (np : 0 < N)
    (C : ℝ) (c : 0 ≤ C) (primes : ∀ p ∈ P, p.Prime) (lower : ∀ p ∈ P, Z ≤ p)
    (a : Finset ℕ → ℝ) (coeff : ∀ D ⊆ P, D.Nonempty → D.prod id ≤ N → |a D| ≤ C^D.card) :
    let S := P.powerset.filter (fun D => D.prod id ≤ N)
    |(∑ D ∈ S, a D / ((D.prod id : ℕ) : ℝ)) -
      (∑ b ∈ window 0 N, ∑ D ∈ S, if D.prod id ∣ b then a D else 0)/(N : ℝ)| ≤
      C*(Real.log 4/Real.log Z)*Real.exp (C*∑ p ∈ P, (1 : ℝ)/p) := by
  classical
  dsimp only
  let S := P.powerset.filter (fun D => D.prod id ≤ N)
  let T := S.filter Finset.Nonempty
  let V := window 0 N
  let q := fun D : Finset ℕ => D.prod id
  let r := fun D => (1 : ℝ)/(q D : ℝ) - (countLevel V (q D) : ℝ)/N
  have nr : (0 : ℝ) < N := by exact_mod_cast np
  have lhs : (∑ D ∈ S, a D / (q D : ℝ)) -
      (∑ b ∈ V, ∑ D ∈ S, if q D ∣ b then a D else 0)/(N : ℝ) =
        ∑ D ∈ S, a D * r D := by
    rw [sum_comm]
    have count (D : Finset ℕ) :
        (∑ b ∈ V, if q D ∣ b then a D else 0) = a D*(countLevel V (q D) : ℝ) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      exact mul_comm _ _
    simp_rw [count]
    simp only [div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
    apply sum_congr rfl
    intro D _
    dsimp [r]
    ring
  have empty : r ∅ = 0 := by
    simp [r,q,V,countLevel,window,nr.ne']
  have trimmed : (∑ D ∈ S, a D * r D) = ∑ D ∈ T, a D * r D := by
    symm
    apply sum_subset (filter_subset _ _)
    intro D hD out
    have de : D = ∅ := by
      by_contra! ne
      exact out (mem_filter.mpr ⟨hD,nonempty_iff_ne_empty.mpr ne⟩)
    simp [de,empty]
  rw [lhs,trimmed]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have each (D : Finset ℕ) (hD : D ∈ T) : |a D * r D| ≤ C^D.card/(N : ℝ) := by
    obtain ⟨dS,ne⟩ := mem_filter.mp hD
    obtain ⟨sub,cap⟩ := mem_filter.mp (show D ∈ S from dS)
    have pos : 0 < q D := prod_pos fun p hp => (primes p (mem_powerset.mp sub hp)).pos
    have ⟨low,hi⟩ := canonical_multiple_density N (q D) np pos
    have rz : 0 ≤ r D := sub_nonneg.mpr hi
    have ru : r D ≤ 1/(N : ℝ) := by dsimp [r]; linarith only [low]
    rw [abs_mul,abs_of_nonneg rz, div_eq_mul_inv]
    exact mul_le_mul (coeff D (mem_powerset.mp sub) ne cap) (by simpa only [one_div] using ru)
      rz (pow_nonneg c _)
  have weight : (∑ D ∈ T, C^D.card) ≤
      C*((N : ℝ)*Real.log 4/Real.log Z)*Real.exp (C*∑ p ∈ P, (1 : ℝ)/p) := by
    have eq : T = P.powerset.filter (fun D => D.Nonempty ∧ D.prod id ≤ N) := by
      ext D
      simp only [T,S,mem_filter]
      tauto
    rw [eq]
    exact feasible_monomial_weight_le P Z N z C c primes lower
  refine (sum_le_sum each).trans ?_
  simp only [div_eq_mul_inv, ← sum_mul]
  have h := mul_le_mul_of_nonneg_right weight (inv_nonneg.mpr nr.le)
  refine h.trans_eq ?_
  calc
    _ = (C*(Real.log 4*(Real.log Z)⁻¹)*Real.exp (C*∑ p ∈ P, (1 : ℝ)/p)) *
        ((N : ℝ)*(N : ℝ)⁻¹) := by ring
    _ = _ := by simp [nr.ne', one_div]

end Erdos708
