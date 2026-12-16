import Erdos708.SlowBoundaryPayment

namespace Erdos708
open Finset Filter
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

end
end Erdos708
