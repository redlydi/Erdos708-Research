import Erdos708.Stage4Arithmetic
import Erdos708.IndependentCoverage

namespace Erdos708
open Finset

theorem capped_prime_pool_binomial_incidence (P J : Finset ℕ) (k : ℕ)
    (prime : ∀ p ∈ P, p.Prime) :
    (∑ b ∈ J, ((P.filter (· ∣ b)).card.choose k:ℝ)) =
      ∑ D ∈ P.powersetCard k, (countLevel J (D.prod id):ℝ) := by
  classical
  have rep (b : ℕ) :
      ((P.filter (· ∣ b)).card.choose k:ℝ) =
        ∑ D ∈ P.powersetCard k, if D.prod id ∣ b then (1:ℝ) else 0 := by
    rw [← sum_filter]
    have masks : (P.powersetCard k).filter (fun D => D.prod id ∣ b) =
        (P.filter (· ∣ b)).powersetCard k := by
      ext D
      simp only [mem_filter,mem_powersetCard]
      constructor
      · rintro ⟨⟨sub,card⟩,dv⟩
        exact ⟨fun p hp => mem_filter.mpr ⟨sub hp,(dvd_prod_of_mem id hp).trans dv⟩,card⟩
      · rintro ⟨sub,card⟩
        exact ⟨⟨sub.trans (filter_subset _ _),card⟩,prod_primes_dvd b (s := D)
          (fun p hp => (prime p (mem_filter.mp (sub hp)).1).prime)
          (fun p hp => (mem_filter.mp (sub hp)).2)⟩
    rw [masks]
    simp
  rw [sum_congr rfl (fun b _ => rep b),sum_comm]
  apply sum_congr rfl
  intro D _
  rw [← sum_filter]
  simp [countLevel]

theorem capped_prime_pool_exact_rank_lower (P J : Finset ℕ) (k : ℕ)
    (prime : ∀ p ∈ P, p.Prime) :
    (∑ D ∈ P.powersetCard k, (countLevel J (D.prod id):ℝ)) -
      (k+1:ℝ)*(∑ D ∈ P.powersetCard (k+1), (countLevel J (D.prod id):ℝ)) ≤
      ((J.filter (fun b => (P.filter (· ∣ b)).card = k)).card:ℝ) := by
  rw [← capped_prime_pool_binomial_incidence P J _ prime,
      ← capped_prime_pool_binomial_incidence P J _ prime,
      mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ J, if (P.filter (· ∣ b)).card = k then (1:ℝ) else 0 := by
      refine sum_le_sum fun b _ => ?_
      let n := (P.filter (· ∣ b)).card
      have h := logarithmic_exact_rank_indicator n k
      by_cases e : n=k
      · change (n.choose k:ℝ) - (k+1:ℝ)*(n.choose (k+1):ℝ) ≤
          if n=k then 1 else 0
        rw [if_pos e] at h ⊢
        exact_mod_cast h
      · change (n.choose k:ℝ) - (k+1:ℝ)*(n.choose (k+1):ℝ) ≤
          if n=k then 1 else 0
        rw [if_neg e] at h ⊢
        exact_mod_cast h
    _ = _ := by rw [← sum_filter]; simp

end Erdos708
