import Erdos708.CappedActualAtoms

namespace Erdos708
open Finset
noncomputable section

/-- Each rank-k row has hinge at least one when the distinct pool
bases have price at least kappa and k*kappa is at least two. -/
theorem capped_prime_pool_hinge_lower (M s k : ℕ) (Q : Finset ℕ) (z : ℕ → ℝ)
    (κ : ℝ) (_kn : 0≤κ) (ku : κ≤1) (rank : 2≤(k:ℝ)*κ)
    (pool : Q⊆primesTo M) (price : ∀ p ∈ primesTo M, 0≤z p)
    (qp : ∀ p ∈ Q, κ≤z p) :
    (((window s M).filter (fun b => (Q.filter (·∣b)).card=k)).card:ℝ) ≤
      ∑ b ∈ window s M, max (cappedActualLoad M z b - 1) 0 := by
  classical
  let T := (window s M).filter (fun b => (Q.filter (·∣b)).card=k)
  have pay (b : ℕ) (bt : b∈T) : 1≤max (cappedActualLoad M z b-1) 0 := by
    obtain ⟨win,cnt⟩ := mem_filter.mp bt
    have bp : 0<b := (Nat.zero_le s).trans_lt (mem_Ioc.mp win).1
    let D := Q.filter (·∣b)
    have DQ : D⊆Q := filter_subset _ _
    have live (p : ℕ) (pd : p∈D) : (1:ℝ)≤b.factorization p := by
      have pp : p.Prime := (mem_filter.mp (pool (DQ pd))).2
      exact_mod_cast (pp.dvd_iff_one_le_factorization bp.ne').mp (mem_filter.mp pd).2
    have sumPrice : (k:ℝ)*κ ≤ cappedActualLoad M z b := calc
      _ = ∑ _p ∈ D, κ := by simp [D,cnt,nsmul_eq_mul]
      _ ≤ ∑ p ∈ D, min (z p*(b.factorization p:ℝ)) 1 := by
        apply sum_le_sum
        intro p pd
        have good := price p (pool (DQ pd))
        have v := mul_le_mul_of_nonneg_left (live p pd) good
        rw [mul_one] at v
        exact le_min ((qp p (DQ pd)).trans v) ku
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (DQ.trans pool)
        (fun p h _ => le_min (mul_nonneg (price p h) (Nat.cast_nonneg _)) zero_le_one)
    exact (show (1:ℝ)≤cappedActualLoad M z b-1 by linarith only [rank,sumPrice]).trans (le_max_left _ _)
  calc
    _ = ∑ _b ∈ T, (1:ℝ) := by simp [T]
    _ ≤ ∑ b ∈ T, max (cappedActualLoad M z b-1) 0 := sum_le_sum pay
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right _ _)

end
end Erdos708
