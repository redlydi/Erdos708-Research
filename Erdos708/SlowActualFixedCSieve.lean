import Erdos708.ShortSieveCompletion
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos708
open Finset Real
open scoped Classical
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§10, first paragraph, and the divisor-remainder application in §3 (3).

This checkpoint supplies the original cutoff floor(M^c), level M^(1/16),
parameter 1/(16c), exact-profile quotient, and the absolute divisor-error
budget at that level. It does not establish the relative rough count.
Candidates pending parent CI compilation and foundational review.

Missing formal dependency, separate from the arithmetic below:
the written proof invokes the dimension-one fundamental lemma with
relative main-term error O(exp(-s)) at level D and s = log D / log U.
No such two-sided declaration was located in the pinned project or
Mathlib source. `Mathlib/NumberTheory/SelbergSieve.lean` supplies
`SelbergSieve.siftedSum_le_mainSum_errSum_of_upperMoebius`, an abstract
upper bound given coefficients; it does not construct the needed upper
and lower coefficients with their quantitative main-term estimates.

The existing `slow_profile_window` instead requires H >= U^(200*ell)
and gives relative error 5*exp(9/10)*exp(-90*ell). At H = M^(1/8)
and log U asymptotic to c*log M, this does not yield the original
O(exp(-1/(16c))) with an absolute implied constant as c tends to zero.
The full relative count is therefore not asserted or supplied as an
input here. This is a missing formalized known theorem, not an
established mathematical gap in the original source.
-/

/-- The original integer cutoff in the fixed-c application. -/
def slowFixedCCutoff (M : ℕ) (c : ℝ) : ℕ := ⌊(M:ℝ)^c⌋₊

/-- The original real sieve level, before taking its integer support. -/
def slowFixedCSieveLevel (M : ℕ) : ℝ := (M:ℝ)^((1:ℝ)/16)

/-- The original lower bound on the sieve parameter. -/
def slowFixedCSieveParameter (c : ℝ) : ℝ := 1/(16*c)

/-- Taking the integer cutoff cannot decrease the parameter available
at the original level: U^(1/(16c)) <= M^(1/16). -/
theorem slow_fixed_c_cutoff_level (M : ℕ) (c : ℝ) (cp : 0 < c) :
    (slowFixedCCutoff M c:ℝ)^(slowFixedCSieveParameter c) ≤
      slowFixedCSieveLevel M := by
  have exponent : c*(1/(16*c)) = (1:ℝ)/16 := by
    field_simp [cp.ne'] <;> ring
  unfold slowFixedCCutoff slowFixedCSieveParameter slowFixedCSieveLevel
  calc
    (⌊(M:ℝ)^c⌋₊:ℝ)^(1/(16*c)) ≤ ((M:ℝ)^c)^(1/(16*c)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg M) c)) (by positivity)
    _ = (M:ℝ)^((1:ℝ)/16) := by
      rw [← Real.rpow_mul (Nat.cast_nonneg M),exponent]

/-- Every bank of the original minimum length has room for the square
of the original sieve level. -/
theorem slow_fixed_c_level_square (M : ℕ) (H : ℝ) (mp : 0 < M)
    (length : (M:ℝ)^((1:ℝ)/8) ≤ H) :
    (slowFixedCSieveLevel M)^2 ≤ H := by
  have square : (slowFixedCSieveLevel M)^2 = (M:ℝ)^((1:ℝ)/8) := by
    unfold slowFixedCSieveLevel
    rw [pow_two,← Real.rpow_add (Nat.cast_pos.mpr mp)]
    norm_num
  exact square.trans_le length

/-- Dividing an exact profile by h*d gives the actual rough interval.
The free-divisor condition includes d = 1 and every external prime. -/
theorem slow_fixed_c_exact_profile_quotient (s M h d : ℕ) (c : ℝ)
    (hp : 0 < h) (dp : 0 < d)
    (free : ∀ p ∈ primesTo (slowFixedCCutoff M c), ¬p ∣ d) :
    ((window s M).filter (fun b => h*d ∣ b ∧
      ∀ p ∈ primesTo (slowFixedCCutoff M c), ¬p ∣ b/h)).card =
      (siftRows (Ioc (s/(h*d)) ((s+M)/(h*d)))
        (primesTo (slowFixedCCutoff M c))).card := by
  exact anchor_exact_profile_quotient s M h d (primesTo (slowFixedCCutoff M c))
    hp dp (fun p hp => (mem_filter.mp hp).2) free

private theorem slow_fixed_c_quotient_multiple_count (s M k d : ℕ)
    (kp : 0 < k) (dp : 0 < d) :
    countLevel (Ioc (s/k) ((s+M)/k)) d =
      countLevel (window s M) (k*d) := by
  have endpoints : s/k ≤ (s+M)/k :=
    Nat.div_le_div_right (Nat.le_add_right s M)
  have interval : Ioc (s/k) ((s+M)/k) =
      window (s/k) ((s+M)/k-s/k) := by
    simp only [window,Nat.add_sub_of_le endpoints]
  rw [interval,countLevel_window _ _ _ dp,Nat.add_sub_of_le endpoints,
    countLevel_window s M (k*d) (Nat.mul_pos kp dp),
    Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul]

/-- The actual quotient has divisor remainder at most one relative to
its real length M/k, uniformly in the original shift and the divisor. -/
theorem slow_fixed_c_quotient_divisor_remainder (s M k d : ℕ)
    (kp : 0 < k) (dp : 0 < d) :
    |(countLevel (Ioc (s/k) ((s+M)/k)) d:ℝ)-((M:ℝ)/k)/d| ≤ 1 := by
  rw [slow_fixed_c_quotient_multiple_count s M k d kp dp]
  simpa only [Nat.cast_mul,div_div] using
    selberg_window_floor_error s M (k*d) (Nat.mul_pos kp dp)

/-- Summing the actual absolute divisor remainders through the original
level costs at most M^(1/16), independently of the shift and profile.
In the profile application k = h*d. -/
theorem slow_fixed_c_quotient_level_remainder (s M k : ℕ) (kp : 0 < k) :
    (∑ d ∈ Icc 1 ⌊slowFixedCSieveLevel M⌋₊,
      |(countLevel (Ioc (s/k) ((s+M)/k)) d:ℝ)-((M:ℝ)/k)/d|) ≤
      slowFixedCSieveLevel M := by
  calc
    _ ≤ ∑ _d ∈ Icc 1 ⌊slowFixedCSieveLevel M⌋₊, (1:ℝ) :=
      sum_le_sum (fun d hd => slow_fixed_c_quotient_divisor_remainder s M k d kp
        (mem_Icc.mp hd).1)
    _ = (⌊slowFixedCSieveLevel M⌋₊:ℝ) := by simp
    _ ≤ slowFixedCSieveLevel M :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg M) _)

end
end Erdos708
