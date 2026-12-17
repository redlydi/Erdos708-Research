import Erdos708.SlowActualFixedMargin
import Erdos708.Cap

namespace Erdos708
open Finset Filter
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§1 (1) and the final paragraph of §8.  The exact full-base cap is
`reports/03-transfer/erdos708-capped-prime-power-atoms.md`, §2 (3).

Return from x = log (1+t) to the original t = log (M/n), and apply the
exact cap after the actual capped dual estimate.  The price vector is
normalized only outside primesTo M.  Both capped and uncapped loads keep
the original prime cutoff, including every valuation on the target.
For large t, the density bound n ≤ M/2 follows from t ≥ log 2.

Candidate pending GitHub CI compilation and foundational audit.  This
file concerns only the dual assertion (1), with no integer rounding or
gluing assertion.
-/

private theorem slow_actual_log_deficit_tendsto :
    Tendsto (fun t : ℝ => Real.log (1+t)) atTop atTop := by
  have shifted : Tendsto (fun t : ℝ => 1+t) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with t ht
    linarith only [ht]
  exact Real.tendsto_log_atTop.comp shifted

/-- §8 in the original deficit variable: the actual capped objective has
coefficient two, uniformly over shifts, sources and locally bounded prime
prices.  The half-density bound follows from the eventual deficit. -/
theorem slow_eventual_actual_capped_dual_t (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ (s M : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → A.Nonempty →
      t = Real.log ((M:ℝ)/A.card) →
      t ≤ 2*Real.log (Real.log (M:ℝ)) →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      objective A (window s M) (slowActualLoad M z) ≤ (2+ε)*(A.card:ℝ) := by
  classical
  filter_upwards [slow_actual_log_deficit_tendsto.eventually
      (slow_eventual_actual_capped_dual ε ep),
    eventually_ge_atTop (0:ℝ),eventually_ge_atTop (Real.log (2:ℝ))] with
    t capped t0 t2
  intro s M A z src ne deficit range price
  have np : (0:ℝ) < A.card := by exact_mod_cast Finset.card_pos.mpr ne
  have mp : (0:ℝ) < M := by
    obtain ⟨a,aa⟩ := ne
    obtain ⟨apos,amax⟩ := mem_Ioc.mp (src aa)
    have positive : 0 < M := by omega
    exact_mod_cast positive
  have expDeficit : Real.exp t = (M:ℝ)/A.card := by
    rw [deficit,Real.exp_log (div_pos mp np)]
  have ratio : (2:ℝ) ≤ (M:ℝ)/A.card := by
    calc
      (2:ℝ) = Real.exp (Real.log (2:ℝ)) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr t2
      _ = _ := expDeficit
  have halfReal : 2*(A.card:ℝ) ≤ M := (le_div_iff₀ np).mp ratio
  have half : 2*A.card ≤ M := by exact_mod_cast halfReal
  have changeDeficit : Real.exp (Real.log (1+t))-1 = t := by
    rw [Real.exp_log (by linarith only [t0] : 0 < 1+t)]
    ring
  let z' : ℕ → ℝ := fun p => if p ∈ primesTo M then z p else 0
  have onPrimes (p : ℕ) (pp : p ∈ primesTo M) : z' p = z p := by
    simp only [z',if_pos pp]
  have nonneg : ∀ p, 0 ≤ z' p := by
    intro p
    by_cases pp : p ∈ primesTo M
    · rw [onPrimes p pp]
      exact (price p pp).1
    · simp only [z',if_neg pp,le_refl]
  have upper : ∀ p ∈ primesTo M, z' p ≤ 1 := by
    intro p pp
    rw [onPrimes p pp]
    exact (price p pp).2
  have same : slowActualLoad M z' = slowActualLoad M z := by
    funext b
    change (∑ p ∈ primesTo M, min (z' p*(b.factorization p:ℝ)) 1) =
      ∑ p ∈ primesTo M, min (z p*(b.factorization p:ℝ)) 1
    apply sum_congr rfl
    intro p pp
    rw [onPrimes p pp]
  have paid := capped s M A z' src half ne (changeDeficit.trans deficit)
    (changeDeficit.trans_le range) nonneg upper
  rw [same] at paid
  exact paid

/-- §1 (1): the original uncapped objective has coefficient two, uniformly
over shifts, sources and prices, as the original deficit tends to infinity
in the range t ≤ 2 log log M.  Prices are restricted only on primesTo M. -/
theorem slow_eventual_actual_uncapped_dual (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, ∀ (s M : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → A.Nonempty →
      t = Real.log ((M:ℝ)/A.card) →
      t ≤ 2*Real.log (Real.log (M:ℝ)) →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      objective A (window s M)
        (fun b => ∑ p ∈ primesTo M, z p*(b.factorization p:ℝ)) ≤
          (2+ε)*(A.card:ℝ) := by
  classical
  filter_upwards [slow_eventual_actual_capped_dual_t ε ep] with t capped_t
  intro s M A z src ne deficit range price
  have cap := objective_le_capped A M s (primesTo M) z
    (fun a aa => by
      obtain ⟨lo,hi⟩ := mem_Ioc.mp (src aa)
      exact ⟨lo,by simpa only [zero_add] using hi⟩)
    (fun p pp => (mem_filter.mp pp).2) (fun p pp => (price p pp).1)
  exact cap.trans (capped_t s M A z src ne deficit range price)

end
end Erdos708
