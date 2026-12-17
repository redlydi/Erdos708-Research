import Erdos708.SlowActualConclusion
import Erdos708.SlowActualIntegerUniform
import Erdos708.CappedActualAdaptive

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §11: glue the established near-dense capped bound to the predecessor's
adaptive bound on the precise obstruction strip and then apply rounding. -/
theorem slow_actual_integer_uniform_from_adaptive (ε : ℝ) (ep : 0<ε) (eu : ε≤1)
    (adaptive : ∃ R : ℝ, 1≤R ∧
      ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (B : Finset ℕ) (z : ℕ → ℝ),
        B⊆window 0 M → B.Nonempty →
        (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
        cappedAdaptiveT M B≤(3/10:ℝ)*log (M:ℝ) →
        R^2*(log (log (log (M:ℝ))))^2≤cappedAdaptiveT M B →
        objective B (window s M) (cappedActualLoad M z)≤(2+ε/4)*(B.card:ℝ)) :
    ∃ N : ℕ, ∃ T : ℝ, ∀ (n : ℕ) (t : ℝ), N≤n → T≤t →
      ∀ (s M : ℕ) (A : Finset ℕ), A.card=n → 4*n≤M →
        A⊆window 0 M → t=log ((M:ℝ)/n) →
        t≤2*log (log (M:ℝ)) → (tau A (window s M):ℝ)≤(2+ε)*n := by
  apply slow_integer_uniform_of_capped_extended_range ε ep eu
  obtain ⟨R,R1,ad⟩ := adaptive
  let C₀ := log (16/ε)
  obtain ⟨M₀,H⟩ := eventually_atTop.1
    (ad.and (slow_actual_integer_upper_strip_scales C₀ R R1))
  have ep4 : 0<ε/4 := by positivity
  filter_upwards [slow_eventual_actual_capped_dual_t (ε/4) ep4,
    eventually_ge_atTop (log (max 1 (M₀:ℝ)))] with t near ht
  intro s M B z sub half ne defT rng pr
  by_cases nearR : t≤2*log (log (M:ℝ))
  · exact near s M B z sub ne defT nearR pr
  have Bp : (0:ℝ)<B.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have B1 : (1:ℝ)≤B.card := by exact_mod_cast (show 1≤B.card from card_pos.mpr ne)
  have Mp : (0:ℝ)<M := Nat.cast_pos.mpr (by have := card_pos.mpr ne; omega)
  have Mbound : (M₀:ℝ)≤M := by
    have e : exp t=(M:ℝ)/B.card := by rw [defT,exp_log (div_pos Mp Bp)]
    calc
      _ ≤ max 1 (M₀:ℝ) := le_max_right _ _
      _ = exp (log (max 1 (M₀:ℝ))) :=
        (exp_log (zero_lt_one.trans_le (le_max_left _ _))).symm
      _ ≤ exp t := exp_le_exp.mpr ht
      _ = (M:ℝ)/B.card := e
      _ ≤ M := div_le_self Mp.le B1
  obtain ⟨caps,scales⟩ := H M (Nat.cast_le.mp Mbound)
  obtain ⟨up,down⟩ := scales t (lt_of_not_ge nearR) rng
  have eq : cappedAdaptiveT M B=t := defT.symm
  exact caps s B z sub ne pr (eq.trans_le up) (eq.symm ▸ down)

end
end Erdos708
