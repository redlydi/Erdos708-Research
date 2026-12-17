import Erdos708.CappedAdaptiveForbiddenBanks
import Erdos708.CappedAdaptiveExternalExpense

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- Predecessor (8), including the exact-valuation loss (7), in
epsilon-threshold form. The prohibited powers are exterior to the
cutoff and coprime to the divided divisor, as in the source. -/
theorem capped_actual_adaptive_forbidden_bank_relative (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s k : ℕ) (Q : Finset (ℕ×ℕ)), 0<k → k≤M →
      let H := (M:ℝ)/k
      let U := cappedAdaptiveU M A
      H ≥ cappedAdaptivePZero M A →
      (∀ u ∈ Q, u.1.Prime ∧ U<u.1 ∧ 0<u.2 ∧ k.Coprime (u.1^u.2) ∧
        1 ≤ (M:ℝ)/↑(k*(u.1^u.2):ℕ)) →
      let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
      let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
      (∑ u ∈ Q, 1/((u.1^u.2:ℕ):ℝ)) ≤ ε/(144*C) →
      let T := (cappedActualExactBank s M k U).filter (fun b => ∀ u ∈ Q, ¬u.1^u.2 ∣ b)
      (1-ε)*(H*Pu) ≤ (T.card:ℝ) ∧ (T.card:ℝ) ≤ (1+ε)*(H*Pu) := by
  filter_upwards [capped_actual_adaptive_forbidden_bank (ε/4) (by positivity),
    capped_actual_adaptive_external_base_expense (ε/4) (by positivity),
    capped_actual_adaptive_bank_geometry] with M bank expense geom
  intro A range lower s k Q kp km H U HH qdata Pu C μ T
  have mass0 : 0≤H*Pu := by
    have Hpos : 0≤H := by
      have hh := (geom A range lower H HH).2.2.2.1
      linarith only [hh]
    have u0 : 0≤Pu := prod_nonneg (fun p hp => by
      have pp : p.Prime := (mem_filter.mp hp).2
      have p1 : (1:ℝ)≤p := by exact_mod_cast pp.one_lt.le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr p1))
    exact mul_nonneg Hpos u0
  let R := k.primeFactors\primesTo U
  let E := (H+1)*(∑ p ∈ R, 1/(p:ℝ))+(R.card:ℝ)
  let m := ∑ u ∈ Q, 1/((u.1^u.2:ℕ):ℝ)
  have cp : 0<C := exp_pos _
  have fee0 := (le_div_iff₀ (show 0<144*C by positivity)).mp μ
  have fee : 72*C*m≤ε/2 := by change m*(144*C)≤ε at fee0; nlinarith only [fee0]
  have expense' : E≤ε/4*(H*Pu) := expense A range lower k kp km HH
  have b := bank A range lower s k Q kp HH qdata
  change (1-ε/4-72*C*m)*(H*Pu)-E ≤ (T.card:ℝ) ∧ (T.card:ℝ) ≤ (1+ε/4)*(H*Pu) at b
  constructor
  · apply le_trans ?_ b.1
    have p := mul_le_mul_of_nonneg_right fee mass0
    nlinarith only [expense',p]
  · exact b.2.trans (mul_le_mul_of_nonneg_right (by linarith only [ep]) mass0)

end
end Erdos708
