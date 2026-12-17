import Erdos708.SlowBoundaryPayment
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Erdos708
open Finset Filter Real Asymptotics
open scoped Topology
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§11, first paragraph. The actual obstruction has size at least ε*n/16;
its deficit lies between t and t+log(16/ε). Choose the obstruction-size
threshold and the capped-dual deficit threshold independently. This is
needed for sequences where n and t grow together at unrelated rates.

The extended capped input, including its upper strip, is still required.
This application alone does not finish the original integer theorem.
Candidate pending GitHub CI compilation and foundational audit.
-/

/-- §11: independent size and deficit thresholds for the original integer
application, conditional on the preceding extended capped estimate. -/
theorem slow_integer_uniform_of_capped_extended_range
    (ε : ℝ) (ep : 0 < ε) (eu : ε ≤ 1)
    (dual : ∀ᶠ t : ℝ in atTop, ∀ (s M : ℕ) (B : Finset ℕ) (z : ℕ → ℝ),
      B ⊆ window 0 M → 2*B.card ≤ M → B.Nonempty →
      t = Real.log ((M:ℝ)/B.card) →
      t ≤ 2*Real.log (Real.log M)+Real.log (16/ε) →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      objective B (window s M) (cappedLoad (primesTo M)
        (fun p j => min (z p*(j:ℝ)) 1)) ≤ (2+ε/4)*B.card) :
    ∃ N : ℕ, ∃ T : ℝ, ∀ (n : ℕ) (t : ℝ), N ≤ n → T ≤ t →
      ∀ (s M : ℕ) (A : Finset ℕ), A.card = n → 4*n ≤ M →
      A ⊆ window 0 M → t = Real.log ((M:ℝ)/n) →
      t ≤ 2*Real.log (Real.log M) →
      (tau A (window s M):ℝ) ≤ (2+ε)*n := by
  classical
  obtain ⟨T,hT⟩ := eventually_atTop.1 dual
  obtain ⟨N,hN⟩ := eventually_atTop.1 (slow_integer_obstruction ε ep eu)
  refine ⟨N+1,T,?_⟩
  intro n t hn ht s M A size wide src te range
  have np : 0 < n := by omega
  have obstruction := hN n (by omega)
  by_contra! bad
  have bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M := by
    intro a ha
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (src ha)
    exact ⟨lo,by simpa only [zero_add] using hi⟩
  obtain ⟨B,bs,low,z,price,gap⟩ := obstruction A M s size wide bounds bad
  have bn : B.card ≤ n := by rw [← size]; exact card_le_card bs
  have nr : (0:ℝ) < n := by exact_mod_cast np
  have mr : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have br : (0:ℝ) < B.card :=
    lt_of_lt_of_le (by positivity : 0 < ε*(n:ℝ)/16) low
  have bp : 0 < B.card := by exact_mod_cast br
  have bn' : (B.card:ℝ) ≤ n := by exact_mod_cast bn
  have logUpper := Real.log_le_log br bn'
  have logLower := Real.log_le_log (show 0 < ε*(n:ℝ)/16 by positivity) low
  rw [Real.log_div (mul_ne_zero ep.ne' nr.ne') (by norm_num : (16:ℝ) ≠ 0),
    Real.log_mul ep.ne' nr.ne'] at logLower
  have eqB : Real.log ((M:ℝ)/B.card) = Real.log (M:ℝ)-Real.log (B.card:ℝ) :=
    Real.log_div mr.ne' br.ne'
  have eqN : t = Real.log (M:ℝ)-Real.log (n:ℝ) :=
    te.trans (Real.log_div mr.ne' nr.ne')
  have eqC : Real.log (16/ε) = Real.log 16-Real.log ε :=
    Real.log_div (by norm_num) ep.ne'
  have lower : T ≤ Real.log ((M:ℝ)/B.card) := by
    linarith only [ht,eqB,eqN,logUpper]
  have upper : Real.log ((M:ℝ)/B.card) ≤
      2*Real.log (Real.log M)+Real.log (16/ε) := by
    linarith only [range,eqB,eqN,eqC,logLower]
  exact (not_lt_of_ge (hT _ lower s M B z (bs.trans src) (by omega)
    (card_pos.mp bp) rfl upper price)) gap

/-- The extra window in §11 enters the preceding capped theorem's
adaptive range, at any fixed lower-scale threshold. -/
theorem slow_actual_integer_upper_strip_scales (C₀ R : ℝ) (hr : 1 ≤ R) :
    ∀ᶠ M : ℕ in atTop, ∀ t : ℝ,
      2 * log (log (M:ℝ)) < t → t ≤ 2 * log (log (M:ℝ)) + C₀ →
      t ≤ (3/10:ℝ) * log (M:ℝ) ∧ R^2 * (log (log (log (M:ℝ))))^2 ≤ t := by
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  have rp : 0 < R := zero_lt_one.trans_le hr
  have Lbound := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).bound
    (show (0:ℝ) < 1/10 by norm_num)
  have Dbound := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).bound
    (show 0 < 1/R^2 by positivity)
  filter_upwards [lt.eventually Lbound, dt.eventually Dbound,
    lt.eventually_ge_atTop (max 1 (10*C₀)), dt.eventually_ge_atTop (1:ℝ)]
    with M lh dh hL hD
  let L := log (M:ℝ)
  let D := log L
  change ‖log L‖ ≤ (1/10:ℝ)*‖L^(1:ℝ)‖ at lh
  change ‖(log D)^(2:ℝ)‖ ≤ (1/R^2)*‖D^(1:ℝ)‖ at dh
  have Lp : 0 < L := zero_lt_one.trans_le ((le_max_left _ _).trans hL)
  have Dp : 0 < D := zero_lt_one.trans_le hD
  have ch : 10*C₀ ≤ L := (le_max_right _ _).trans hL
  have ld : D ≤ (1/10:ℝ)*L := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs, rpow_one, abs_of_pos Lp] using lh)
  have dd : (log D)^2 ≤ (1/R^2)*D := by
    simpa only [rpow_two, rpow_one, Real.norm_eq_abs, abs_of_pos Dp,
      abs_of_nonneg (sq_nonneg (log D))] using dh
  have rr : 0 < R^2 := sq_pos_of_pos rp
  have mp := mul_le_mul_of_nonneg_left dd rr.le
  have e : R^2 * ((1/R^2)*D) = D := by field_simp [rr.ne']
  rw [e] at mp
  intro t tl tu
  change 2*D < t at tl
  change t ≤ 2*D+C₀ at tu
  change t ≤ (3/10:ℝ)*L ∧ R^2*(log D)^2 ≤ t
  constructor
  · linarith only [tu, ld, ch]
  · linarith only [mp, tl, Dp]

end
end Erdos708
