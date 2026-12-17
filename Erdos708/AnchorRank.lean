import Erdos708.DenseFactorial

namespace Erdos708
open Finset

private theorem falling_rank (n k : ℕ) :
    0 ≤ falling k (n:ℝ) ∧ (k ≤ n → (k.factorial:ℝ) ≤ falling k (n:ℝ)) := by
  induction k generalizing n with
  | zero => simp [falling]
  | succ k ih =>
    cases n with
    | zero => simp [falling]
    | succ n =>
      rw [falling,Nat.cast_succ,add_sub_cancel_right,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
      exact ⟨mul_nonneg (by positivity) (ih n).1,fun h =>
        mul_le_mul (by exact_mod_cast h) ((ih n).2 (Nat.le_of_succ_le_succ h))
          (Nat.cast_nonneg _) (by positivity)⟩

/-- Anchor report, Lemma 3. The finite rank tail also applies after
fixing a coprime divisor d. For d = 1 it gives the canonical exclusion
bound M times the kth power of the reciprocal mass divided by k!. -/
theorem anchor_rank_tail (M d k : ℕ) (P : Finset ℕ) (mp : 0 < M) (dp : 0 < d)
    (primes : ∀ p ∈ P, p.Prime) (free : ∀ p ∈ P, Nat.Coprime d p) :
    (((window 0 M).filter (fun b => d ∣ b ∧ k ≤ (P.filter (· ∣ b)).card)).card : ℝ) ≤
      (M:ℝ) * (reciprocalMass P)^k / ((d:ℝ)*k.factorial) := by
  have upper := (factorial_average_bounds M d P k mp dp (fun p h => (primes p h).pos)
    (fun p h q g => (Nat.coprime_primes (primes p h) (primes q g)).mpr) free
    0 1 le_rfl zero_le_one (fun p h => (div_le_one (by exact_mod_cast (primes p h).pos :
      (0:ℝ)<p)).mpr (by exact_mod_cast (primes p h).pos)) (Or.inl rfl)).2
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  have kr : (0:ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have step (b : ℕ) (_ : b ∈ window 0 M) :
      (if d ∣ b ∧ k ≤ (P.filter (· ∣ b)).card then (1:ℝ) else 0) * k.factorial ≤
      if d ∣ b then falling k (saturationLoad P b) else 0 := by
    rw [show saturationLoad P b = ((P.filter (· ∣ b)).card:ℝ) by simp [saturationLoad,sum_boole]]
    by_cases dv : d ∣ b
    · rw [if_pos dv]
      split
      · next h => rw [one_mul]; exact (falling_rank _ k).2 h.2
      · rw [zero_mul]; exact (falling_rank _ k).1
    · simp [dv]
  have low := sum_le_sum step
  rw [← sum_mul,sum_boole] at low
  unfold factorialAverage at upper
  rw [div_le_div_iff₀ mr dr] at upper
  apply (le_div_iff₀ (mul_pos dr kr)).mpr
  linarith only [mul_le_mul_of_nonneg_right low dr.le,upper]

end Erdos708
