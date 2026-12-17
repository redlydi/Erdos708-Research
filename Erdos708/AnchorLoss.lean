import Erdos708.AnchorRank
import Erdos708.PrimeBand

namespace Erdos708
open Finset Real Filter

private theorem rank_decay (C : ℝ) (cp : 0 < C) :
    ∀ᶠ D : ℝ in atTop, ∀ k : ℕ, 5*D/log D ≤ (k:ℝ) →
      C^k / (k.factorial:ℝ) ≤ exp (-3*D) := by
  filter_upwards [eventually_gt_atTop 1, tendsto_log_atTop.eventually
    (eventually_ge_atTop (5*(log 5 + log C + 1)))] with D hd big k hk
  have dp : 0 < D := by linarith
  have lp := log_pos hd
  have kp : (0:ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have l := log_le_log (div_pos (by positivity) lp) hk
  rw [log_div (by positivity) lp.ne',log_mul (by norm_num) dp.ne'] at l
  have a := log_le_sub_one_of_pos (div_pos lp (by norm_num : (0:ℝ)<5))
  rw [log_div lp.ne' (by norm_num)] at a
  have b : 3/5 * log D ≤ log k - log C - 1 := by
    change 5*(log 5 + log C + 1) ≤ log D at big
    linarith [log_pos (by norm_num : (1:ℝ)<5)]
  have f := log_le_log (div_pos (pow_pos kp k) (by positivity))
    (pow_div_factorial_le_exp k kp.le k)
  rw [log_div (by positivity) (by positivity),log_pow,log_exp] at f
  apply (log_le_log_iff (by positivity) (exp_pos _)).mp
  rw [log_div (by positivity) (by positivity),log_pow,log_exp]
  linarith only [f,mul_le_mul_of_nonneg_left b kp.le,(div_le_iff₀ lp).mp hk]

/-- Anchor report, Lemma 3. Uniform epsilon form of the omitted load estimate.
The lower bound n ≥ c M/log M is the only side of comparability needed. -/
theorem anchor_omitted_load (C c ε : ℝ) (cp : 0 < C) (cn : 0 < c) (ep : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (n : ℕ) (P A : Finset ℕ) (X : ℕ → ℝ),
      c * M ≤ n * log M →
      (∀ p ∈ P, p.Prime) → reciprocalMass P ≤ C →
      A ⊆ window 0 M → (∀ a ∈ A, X a ≤ log M / log 2) →
      ∑ a ∈ A.filter (fun a => ⌈5 * log (log M) / log (log (log M))⌉₊ <
        (P.filter (· ∣ a)).card), X a ≤ ε * n := by
  have lim := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have two := log_pos (by norm_num : (1:ℝ) < 2)
  filter_upwards [eventually_gt_atTop 1, (tendsto_log_atTop.comp lim).eventually
    (rank_decay C cp), lim.eventually (eventually_ge_atTop (1/(ε*c*log 2)))]
    with M hm decay large n P A X size primes mass sub weight
  let L := log M
  let k := ⌈5 * log L / log (log L)⌉₊
  have lp : 0 < L := log_pos (by exact_mod_cast hm)
  have d : C^k / (k.factorial:ℝ) ≤ 1/L^3 := by
    have h := decay k (Nat.le_ceil _)
    change C^k / (k.factorial:ℝ) ≤ exp (-3 * log L) at h
    rwa [neg_mul,exp_neg,show (3:ℝ)*log L = log (L^3) by rw [log_pow]; norm_num,
      exp_log (by positivity),← one_div] at h
  have count := anchor_rank_tail M 1 k P (by omega) (by decide) primes
    (fun p _ => Nat.coprime_one_left _)
  rw [Nat.cast_one,one_mul,mul_div_assoc] at count
  have pos : 0 ≤ reciprocalMass P := by unfold reciprocalMass; exact sum_nonneg fun i _ => by positivity
  have est := count.trans (mul_le_mul_of_nonneg_left
    ((div_le_div_of_nonneg_right (pow_le_pow_left₀ pos mass k)
      (Nat.cast_nonneg _)).trans d) (Nat.cast_nonneg _))
  let S := A.filter (fun a => k < (P.filter (· ∣ a)).card)
  have card : (S.card:ℝ) ≤ M * (1/L^3) := by
    refine le_trans ?_ est
    apply Nat.cast_le.mpr
    apply card_le_card
    intro a ha
    obtain ⟨ha,h⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨sub ha,one_dvd _,h.le⟩
  change 1/(ε*c*log 2) ≤ L at large
  have one := (div_le_iff₀ (by positivity)).mp large
  calc
    ∑ a ∈ S, X a ≤ ∑ _a ∈ S, L / log 2 :=
      sum_le_sum fun a ha => weight a (mem_filter.mp ha).1
    _ = (S.card:ℝ) * (L/log 2) := by simp
    _ ≤ M * (1/L^3) * (L/log 2) := mul_le_mul_of_nonneg_right card (by positivity)
    _ = M / (L^2 * log 2) := by field_simp; ring
    _ ≤ ε * n := by
      rw [div_le_iff₀ (by positivity)]
      change c * M ≤ n * L at size
      linarith only [mul_le_mul_of_nonneg_left one (Nat.cast_nonneg M),
        mul_le_mul_of_nonneg_right size (show 0 ≤ ε*L*log 2 by positivity)]

end Erdos708
