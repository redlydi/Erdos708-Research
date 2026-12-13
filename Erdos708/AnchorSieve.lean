import Erdos708.LongSieve

namespace Erdos708
open Finset Real Filter

/-- Uniform relative error (3) for the report's actual cutoff.
D = log log M and B = log U. The factors of V are split at log p = B/D². -/
theorem anchor_sieve_asymptotic (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, let B := exp D / (D^2 * log D)
                       ∀ (z H : ℝ) (Q P : Finset ℕ),
                        0 ≤ z →
                        (∀ q ∈ Q, q.Prime ∧ log q ≤ B/D^2) →
                        (∀ p ∈ P, p.Prime ∧ B/D^2 < log p ∧ log p ≤ B) →
                        exp (200*log D*B) ≤ H →
                        let V := sieveProd Q (-1)*sieveProd P (-1)
                        let K := Ioc ⌊z⌋₊ ⌊z+H⌋₊
                        |((siftRows (siftRows K Q) P).card:ℝ) - H*V| ≤ ε*(H*V) := by
  filter_upwards [eventually_ge_atTop (exp 10000),eventually_ge_atTop 7200000,
    eventually_ge_atTop (7/ε)] with D large dd de
  let B := exp D / (D^2 * log D)
  have dp : 0 < D := by linarith
  have lp : 10000 ≤ log D := (le_log_iff_exp_le dp).mpr large
  have l : 0 < log D := by linarith
  have a : 10000 ≤ B/D^2 := by
    unfold B
    rw [le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
    refine le_trans ?_ (pow_div_factorial_le_exp D dp.le 6)
    norm_num [Nat.factorial]
    have low : 7200000 * log D ≤ D^2 := by nlinarith [log_le_sub_one_of_pos dp]
    linarith only [mul_le_mul_of_nonneg_right low (show 0 ≤ D^4 by positivity)]
  have u : B ≤ exp D := div_le_self (exp_pos _).le
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (by linarith))
  dsimp only
  intro z H Q P zp small band length
  have h := real_window_sieve z H D (B/D^2) B Q P zp large a
    (div_mul_cancel₀ _ (by positivity)).symm u small band length
  have err : 7*exp (-26*log D) ≤ ε := by
    have r : exp (-26*log D) ≤ 1/D := by
      rw [one_div,show D⁻¹ = (exp (log D))⁻¹ by rw [exp_log dp]]
      rw [← exp_neg]
      exact exp_le_exp.mpr (by linarith)
    have b := (div_le_iff₀ ep).mp de
    refine (mul_le_mul_of_nonneg_left r (by norm_num : (0:ℝ) ≤ 7)).trans ?_
    rw [← mul_div_assoc, mul_one,div_le_iff₀ dp]
    linarith
  dsimp only at h ⊢
  have nonneg := le_trans (abs_nonneg _) h
  exact h.trans (mul_le_mul_of_nonneg_right err
    (nonneg_of_mul_nonneg_right nonneg (by positivity)))

end Erdos708
