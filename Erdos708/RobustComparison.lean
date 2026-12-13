import Erdos708.MomentDuality

namespace Erdos708
open Finset
variable {R D J : Type*} [Fintype R] [Fintype D] [Fintype J]

/-- Moment projection (13). R indexes masks and D the nonempty feasible
faces. The source bound is needed only on the support of the source. -/
theorem robust_certificate_transfer (M : R → D → ℝ) (a c : D → ℝ)
    (μ ν L U loss : R → ℝ) (mp : 0 ≤ μ) (np : 0 ≤ ν)
    (box : ∀ d, |a d| ≤ c d)
    (src : ∀ r, 0 < μ r → L r - loss r ≤ maskEval M a r)
    (dst : ∀ r, maskEval M a r ≤ U r) :
    (∑ r, μ r * L r) - ∑ r, μ r * loss r ≤
      (∑ r, ν r * U r) + momentPenalty M c μ ν := by
  have lower : (∑ r, μ r * L r) - ∑ r, μ r * loss r ≤ ∑ r, μ r * maskEval M a r := by
    rw [← sum_sub_distrib]
    refine sum_le_sum fun r _ => ?_
    rw [← mul_sub]
    rcases (mp r).eq_or_lt with e|h
    · simp [← show 0 = μ r from e]
    exact mul_le_mul_of_nonneg_left (src r h) h.le
  have upper : (∑ r, ν r * maskEval M a r) ≤ ∑ r, ν r * U r :=
    sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (dst r) (np r)
  refine lower.trans (le_trans ?_ (add_le_add_right upper _))
  rw [mask_moment_pairing,mask_moment_pairing,← sub_le_iff_le_add',← sum_sub_distrib]
  refine sum_le_sum fun d _ => ?_
  rw [← mul_sub,abs_sub_comm]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (box d) (abs_nonneg _))

/-- Theorem 3 (17) conditional on the certificate of (15)–(16).
I is the singleton incidence matrix. M is the feasible incidence matrix. -/
theorem variance_robust_of_certificate (M : R → D → ℝ) (I : R → J → ℝ)
    (a : D → ℝ) (w : J → ℝ) (μ ν L U : R → ℝ) (mp : 0 ≤ μ) (np : 0 ≤ ν)
    (box : ∀ d, |a d| ≤ 1)
    (src : ∀ r, 0 < μ r → L r - 1/2 * (∑ j, w j*(1-w j)*I r j) ≤ maskEval M a r)
    (dst : ∀ r, maskEval M a r ≤ U r) :
    (∑ r, μ r * L r) ≤ (∑ r, ν r * U r) +
      (∑ d, |maskMoment M μ d - maskMoment M ν d|) +
      1/2 * ∑ j, w j*(1-w j)*maskMoment I μ j := by
  have b := robust_certificate_transfer M a (fun _ => 1) μ ν L U
    (fun r => 1/2 * (∑ j, w j*(1-w j)*I r j)) mp np box src dst
  have e := mask_moment_pairing I (fun j => w j*(1-w j)) μ
  unfold maskEval at e
  simp only [momentPenalty,one_mul,mul_left_comm (μ _) (1/2:ℝ),← mul_sum,e,
    abs_sub_comm (maskMoment M ν _) (maskMoment M μ _)] at b
  linarith only [b]

end Erdos708
