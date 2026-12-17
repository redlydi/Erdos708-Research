import Erdos708.CappedAdaptiveProfileSumming
import Erdos708.AnalyticFiniteInputs

namespace Erdos708
open Finset Filter
noncomputable section

/-- §9: the second-largest regular-factor estimate uniformly bounds the
full regular price for an exact finite list, even at rank zero or one. -/
theorem capped_regular_list_total_bound
    (R P : Finset ℕ) (M : ℕ) (z : ℕ → ℝ) (τ : ℝ) (tn : 0≤τ)
    (sub : R⊆P) (pos : ∀ p∈R, 0<p) (fit : R.prod id≤M)
    (price : ∀ p∈P, z p≤1)
    (second : ∀ (p r : ℕ) (L : List ℕ), p∈P →
      (∀ a∈L, a∈P ∧ a≤r) → p*L.prod*r≤M → z p+(L.map z).sum≤1+τ) :
    R.sum z≤2+τ := by
  classical
  by_cases rank : 2≤R.card
  · obtain ⟨q,hq,_,qsum⟩ := slow_regular_second_label_selection R P M z τ sub pos rank fit second
    linarith only [qsum,price q (sub hq)]
  · have cr : R.card≤1 := by omega
    rcases card_le_one.mp cr with same
    by_cases hn : R.Nonempty
    · obtain ⟨q,hq⟩ := hn
      have req : R={q} := by
        ext u
        exact ⟨fun hu => mem_singleton.mpr (same u hu q hq),
          fun hu => mem_singleton.mp hu ▸ hq⟩
      rw [req,sum_singleton]
      linarith only [price q (sub hq),tn]
    · rw [not_nonempty_iff_eq_empty.mp hn,sum_empty]
      linarith only [tn]

/-- §9: turn the relative bank loss into an additive loss using a
uniform upper bound on the source price, not on the target hinge. -/
theorem capped_relative_source_loss
    (src target mass cap ε τ : ℝ)
    (mp : 0≤mass) (cn : 0≤cap) (en : 0≤ε) (e1 : ε<1) (tn : 0≤τ)
    (bound : src≤cap*mass)
    (relative : src≤((1+ε)/(1-ε))*target+τ*mass) :
    src≤target+(2*ε*cap+τ)*mass := by
  have ep : 0<1+ε := by linarith only [en]
  have em : 0<1-ε := by linarith only [e1]
  have r := mul_le_mul_of_nonneg_left relative ((div_nonneg em.le ep.le))
  have eq : ((1-ε)/(1+ε))*((1+ε)/(1-ε))=1 := by field_simp [em.ne',ep.ne']
  rw [mul_add,← mul_assoc,eq,one_mul] at r
  have w : (1-ε)/(1+ε)≤1 := (div_le_iff₀ ep).mpr (by linarith only [en])
  have t := mul_le_mul_of_nonneg_right w (mul_nonneg tn mp)
  have f : 1-(1-ε)/(1+ε)≤2*ε := by
    have q : 1-(1-ε)/(1+ε)=2*ε/(1+ε) := by field_simp [ep.ne']; ring
    rw [q]
    apply (div_le_iff₀ ep).mpr
    nlinarith only [sq_nonneg ε]
  have fp : 0≤1-(1-ε)/(1+ε) := sub_nonneg.mpr w
  have u := (mul_le_mul_of_nonneg_left bound fp).trans (mul_le_mul_of_nonneg_right f (mul_nonneg cn mp))
  nlinarith only [r,t,u]

end
end Erdos708
