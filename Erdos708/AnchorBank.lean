import Erdos708.AnchorSieve
import Erdos708.Interpolation

namespace Erdos708
open Finset Real Filter

private theorem residual_room (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ D : ℝ in atTop, ∀ (R : Finset ℕ) (t : ℕ → ℝ) (q : ℕ),
      ε ≤ ∑ p ∈ R, t p → (∀ p ∈ R, t p ≤ 2*log D/D) →
      200*log D ≤ ((R.erase q).card:ℝ) := by
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop (2412/ε)),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),eventually_gt_atTop 0]
    with D big l dp R t q mass cap
  have e := pow_div_factorial_le_exp (log D) (by linarith) 3
  rw [exp_log dp] at e
  norm_num [Nat.factorial] at e
  have b : 402*(log D)^2 ≤ ε * D := by
    have x := (div_le_iff₀ ep).mp big
    linarith only [mul_le_mul_of_nonneg_left e ep.le,
      mul_le_mul_of_nonneg_right x (sq_nonneg (log D))]
  have m := mass.trans (sum_le_sum cap)
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,le_div_iff₀ dp] at m
  have card : (R.card:ℝ) ≤ (R.erase q).card + (1:ℝ) := by
    by_cases h : q ∈ R
    · exact_mod_cast (show R.card ≤ (R.erase q).card + 1 by
        rw [card_erase_of_mem h]; omega)
    · simp [erase_eq_of_not_mem h]
  apply le_of_mul_le_mul_right _ (show 0 < log D by linarith)
  nlinarith [mul_le_mul_of_nonneg_right card (show 0 ≤ log D by linarith)]

/-- Singleton bank in the quotient by hqd. The residual support R on a
source row may contain the fixed prime q, which is removed before counting.
No lower bound on H is assumed. -/
theorem anchor_single_bank (ε δ : ℝ) (ep : 0 < ε) (hp : 0 < δ) :
    ∀ᶠ D : ℝ in atTop, let B := exp D / (D^2 * log D)
                       ∀ (z H : ℝ) (Q P R : Finset ℕ) (q b : ℕ) (t : ℕ → ℝ),
                        0 ≤ z → 0 < b → (b:ℝ) ≤ H →
                        (∀ p ∈ R, p.Prime ∧ B < log p ∧ (p ≠ q → p ∣ b)) →
                        ε ≤ ∑ p ∈ R, t p → (∀ p ∈ R, t p ≤ 2*log D/D) →
                        (∀ p ∈ Q, p.Prime ∧ log p ≤ B/D^2) →
                        (∀ p ∈ P, p.Prime ∧ B/D^2 < log p ∧ log p ≤ B) →
                        let V := sieveProd Q (-1)*sieveProd P (-1)
                        let K := Ioc ⌊z⌋₊ ⌊z+H⌋₊
                        (1-δ)*(H*V) ≤ ((siftRows (siftRows K Q) P).card:ℝ) := by
  filter_upwards [residual_room ε ep,anchor_sieve_asymptotic δ hp,eventually_gt_atTop 1]
    with D room sieve big
  intro B z H Q P R q b t zp bp bh primes mass cap small band
  have pos := log_pos big
  have br : 0 ≤ B := by unfold B; positivity
  have dv : (R.erase q).prod id ∣ b := prod_primes_dvd b
    (fun p h => (primes p (mem_erase.mp h).2).1.prime)
    (fun p h => (primes p (mem_erase.mp h).2).2.2 (mem_erase.mp h).1)
  have length : exp (200*log D*B) ≤ H := by
    refine le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (room R t q mass cap) br)) ?_
    rw [exp_nat_mul,← prod_const]
    have m : (∏ _p ∈ R.erase q, exp B) ≤ ∏ p ∈ R.erase q, (p:ℝ) := by
      apply prod_le_prod (fun _ _ => (exp_pos _).le)
      intro p h
      obtain ⟨pr,l,_⟩ := primes p (mem_erase.mp h).2
      exact (le_log_iff_exp_le (by exact_mod_cast pr.pos : (0:ℝ)<p)).mp l.le
    refine m.trans (le_trans ?_ bh)
    simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd bp dv)
  have e := (abs_le.mp (sieve z H Q P zp small band length)).1
  dsimp only
  rw [sub_mul,one_mul]
  linarith only [e]

end Erdos708
