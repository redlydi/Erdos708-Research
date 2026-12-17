import Mathlib.NumberTheory.ArithmeticFunction
import Erdos708.ExactLists
import Mathlib.Tactic.Ring

namespace Erdos708
open Finset

private theorem factor_bound (k e p : ℕ) (kpos : 0 < k) (p2 : 2 ≤ p) :
    (e+1)^k ≤ (if p < 2^k then k^k else 1) * p^e := by
  by_cases small : p < 2^k
  · rw [if_pos small]
    let q := e/k
    have eBound : e+1 ≤ k*(q+1) :=
      Nat.lt_of_div_lt_div (show e/k < (k*(q+1))/k by
        rw [Nat.mul_div_cancel_left _ kpos]
        exact Nat.lt_succ_self _)
    have qBound : q+1 ≤ 2^q := Nat.lt_two_pow_self
    calc
      _ ≤ (k*(q+1))^k := Nat.pow_le_pow_left eBound _
      _ = k^k*(q+1)^k := mul_pow ..
      _ ≤ k^k*(2^q)^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left qBound _)
      _ = k^k*2^(q*k) := by rw [pow_mul]
      _ ≤ k^k*p^e := Nat.mul_le_mul_left _
        ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (Nat.div_mul_le_self e k)).trans
          (Nat.pow_le_pow_left p2 _))
  · rw [if_neg small,one_mul]
    calc
      _ ≤ (2^e)^k := Nat.pow_le_pow_left Nat.lt_two_pow_self _
      _ = (2^k)^e := by rw [← pow_mul, Nat.mul_comm e k, pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left (le_of_not_gt small) _

/-- Uniform divisor bound in integer power form. For each k > 0, the
k-th power of the divisor count is at most an explicit constant times n.
This implies a subpower bound by taking arbitrarily large k. -/
theorem divisor_count_power_bound (n k : ℕ) (npos : 0 < n) (kpos : 0 < k) :
    n.divisors.card^k ≤ (k^k)^(2^k) * n := by
  let P := n.primeFactors
  let small := fun p : ℕ => if p < 2^k then k^k else 1
  have split : (∏ p ∈ P, small p) = (k^k)^(P.filter (· < 2^k)).card := by
    dsimp [small]
    rw [← prod_filter]
    simp
  have smalls : (P.filter (· < 2^k)).card ≤ 2^k := by
    calc
      _ ≤ (range (2^k)).card := ?_
      _ = _ := card_range _
    exact card_le_card fun p hp => mem_range.mpr (mem_filter.mp hp).2
  have prodAtom : (∏ p ∈ P, p^n.factorization p) = n :=
    Nat.factorization_prod_pow_eq_self npos.ne'
  rw [Nat.card_divisors npos.ne']
  change (∏ p ∈ P, (n.factorization p+1))^k ≤ _
  rw [← prod_pow]
  calc
    _ ≤ ∏ p ∈ P, small p * p^n.factorization p := by
      exact prod_le_prod' fun p hp => factor_bound k (n.factorization p) p kpos
        (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (k^k)^(P.filter (· < 2^k)).card * n := by rw [prod_mul_distrib,split,prodAtom]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pow_pos kpos) smalls)

/-- Each squarefree subproduct corresponds to a distinct divisor. The
number of prime subsets, which appears in the list error, is controlled
by the same divisor bound. -/
theorem pow_prime_support_le_divisor_count (n : ℕ) (pos : 0 < n) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [Nat.card_divisors pos.ne', ← prod_const]
  apply prod_le_prod'
  intro p hp
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
  have := prime.factorization_pos_of_dvd pos.ne' div
  omega

/-- The divisor count used in the gcd bounds is the usual count of
positive divisors. -/
theorem canonical_divisors_eq (n : ℕ) (pos : 0 < n) :
    (window 0 n).filter (· ∣ n) = n.divisors := by
  ext d
  constructor
  · intro hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,pos.ne'⟩
  · intro hd
    obtain ⟨div,_⟩ := Nat.mem_divisors.mp hd
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_dvd_of_pos div pos,
      by simpa using Nat.le_of_dvd pos div⟩,div⟩

/-- Exact lists have a uniform density lower bound when the
inclusion-exclusion error is at most half the main term. -/
theorem exactList_lower_of_divisor_bound (s M h B : ℕ) (hp : 0 < h) (bp : 0 < B)
    (divisors : h.divisors.card ≤ B) (large : 2*h*B^2 ≤ M) :
    ((M : ℝ)/h)/(2*(B : ℝ)) ≤ ((exactList s M h).card : ℝ) := by
  let E : ℝ := (2 : ℝ)^h.primeFactors.card
  have ep : 0 < E := by positivity
  have hr : (0 : ℝ) < h := by exact_mod_cast hp
  have br : (0 : ℝ) < B := by exact_mod_cast bp
  have eB : E ≤ (B : ℝ) := by
    dsimp [E]
    exact_mod_cast (pow_prime_support_le_divisor_count h hp).trans divisors
  have pr : E⁻¹ ≤ ∏ p ∈ h.primeFactors, (1 - 1/(p : ℝ)) := by
    dsimp [E]
    rw [← inv_pow, ← prod_const]
    apply prod_le_prod
    · intro p _
      norm_num
    · intro p hp
      have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have pp : (0 : ℝ) < p := by linarith
      have recip : (1 : ℝ)/(p : ℝ) ≤ 1/2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) p2
      norm_num at *
      linarith
  have productBound : ((M : ℝ)/h)/B ≤
      (M : ℝ)/h * ∏ p ∈ h.primeFactors, (1 - 1/(p : ℝ)) := by
    rw [div_eq_mul_inv ((M : ℝ)/h)]
    exact mul_le_mul_of_nonneg_left ((inv_anti₀ ep eB).trans pr) (by positivity)
  have size : 2*(B : ℝ) ≤ ((M : ℝ)/h)/B := by
    apply (le_div_iff₀ br).mpr
    apply (le_div_iff₀ hr).mpr
    have big : (2 : ℝ)*h*B^2 ≤ M := by exact_mod_cast large
    linarith only [show (2*(B : ℝ)*B)*h = 2*h*B^2 by ring, big]
  have err := (abs_le.mp (exactList_euler_error s M h hp)).1
  change -E ≤ _ at err
  have half : ((M : ℝ)/h)/(2*(B : ℝ)) = (((M : ℝ)/h)/B)/2 := by ring
  rw [half]
  linarith

end Erdos708
