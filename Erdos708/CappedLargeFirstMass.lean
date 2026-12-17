import Erdos708.PrimeLog
import Erdos708.CappedActualAdaptive

namespace Erdos708
open Finset Filter Real

theorem capped_large_first_prime_mass (M : ℕ) (κ ell : ℝ)
    (m1 : 1 < M) (κ0 : 0 < κ) (κ1 : κ ≤ 1) (e1 : 1 ≤ ell)
    (ek : 1/ell^2 ≤ κ)
    (large : 4 ≤ (M:ℝ)^(κ/4)) (P : Finset ℕ)
    (prime : ∀ p ∈ P, p.Prime ∧ (M:ℝ)^(κ/4) < (p:ℝ) ∧ p ≤ M) :
    (∑ p ∈ P, (1:ℝ)/p) ≤ log 8+2*log ell+10/log 2 := by
  let X := (M:ℝ)^(κ/4)
  let N := ⌊X⌋₊
  have large' : 4 ≤ X := large
  have m1r : (1:ℝ) < M := by exact_mod_cast m1
  have m0 : (0:ℝ) < M := by linarith
  have n2 : 2 ≤ N := Nat.le_floor (by norm_num; linarith only [large'])
  have n2r : (2:ℝ) ≤ N := by exact_mod_cast n2
  have n0 : (0:ℝ) < N := by linarith
  have x0 : 0 < X := by linarith
  have leX : (N:ℝ) ≤ X := Nat.floor_le x0.le
  have nm : N ≤ M := by
    have xM : X ≤ (M:ℝ) := by
      dsimp [X]
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le m1r.le (by linarith : κ/4 ≤ (1:ℝ))
    exact_mod_cast leX.trans xM
  have inc : primesTo N ⊆ primesTo M := by
    intro p hp
    simp only [primesTo, mem_filter, mem_range] at hp ⊢
    exact ⟨by omega,hp.2⟩
  have sub : P ⊆ primesTo M \ primesTo N := by
    intro p hp
    obtain ⟨pp,lo,hi⟩ := prime p hp
    simp only [mem_sdiff,primesTo,mem_filter,mem_range]
    refine ⟨⟨by omega,pp⟩,fun h => ?_⟩
    have hh : (p:ℝ) ≤ N := by exact_mod_cast (show p≤N by omega)
    exact (not_le_of_gt lo) (hh.trans leX)
  have he := (abs_le.mp (prime_reciprocal_band_estimate N M n2 nm)).2
  have main := sum_sdiff (f := fun p : ℕ => (1:ℝ)/p) inc
  have base : (∑ p ∈ P, (1:ℝ)/p) ≤
      log (log (M:ℝ))-log (log (N:ℝ))+10/log (N:ℝ) := by
    have z := sum_le_sum_of_subset_of_nonneg sub (fun p _ _ => by positivity : ∀ p ∈ primesTo M \ primesTo N,
      p ∉ P → 0 ≤ (1:ℝ)/p)
    linarith only [z,he,main]
  have x_le : X ≤ (N:ℝ)^2 := by
    have ff := (Nat.lt_floor_add_one X).le
    change X ≤ (N:ℝ)+1 at ff
    have twice := mul_le_mul_of_nonneg_right n2r n0.le
    nlinarith only [ff,twice,n2r]
  have nlog := log_le_log x0 x_le
  rw [log_pow,show log X = κ/4*log (M:ℝ) by dsimp [X]; rw [log_rpow m0]] at nlog
  norm_num at nlog
  have logM0 : 0 < log (M:ℝ) := log_pos m1r
  have logN0 : 0 < log (N:ℝ) := log_pos (by linarith)
  have d : κ/8*log (M:ℝ) ≤ log (N:ℝ) := by linarith only [nlog]
  have hd := log_le_log (show 0 < κ/8*log (M:ℝ) by positivity) d
  rw [log_mul (by positivity : κ/8 ≠ 0) logM0.ne',log_div κ0.ne' (by norm_num : (8:ℝ) ≠ 0)] at hd
  have ep : 0 < ell := by linarith
  have inv : -2*log ell ≤ log κ := by
    have z := log_le_log (by positivity : 0 < 1/ell^2) ek
    rw [log_div one_ne_zero (pow_pos ep _).ne',log_one,log_pow] at z
    norm_num at z
    linarith only [z]
  have eb := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 10)
    (log_pos (by norm_num : (1:ℝ)<2)) (log_le_log (by norm_num) n2r)
  linarith only [base,hd,inv,eb]

end Erdos708
