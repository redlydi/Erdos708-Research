import Erdos708.CappedAdaptiveBankGeometry
import Erdos708.CappedAdaptiveShort

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- Predecessor §4 (8) at the actual parameters and on arbitrary shifted
windows. The exact valuation exclusions of the divided divisor appear
as a separate additive cost. No relative assertion is made for short
quotients. -/
theorem capped_actual_adaptive_forbidden_bank (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s k : ℕ) (Q : Finset (ℕ×ℕ)), 0<k →
      let H := (M:ℝ)/k
      let U := cappedAdaptiveU M A
      H ≥ cappedAdaptivePZero M A →
      (∀ u ∈ Q, u.1.Prime ∧ U<u.1 ∧ 0<u.2 ∧ k.Coprime (u.1^u.2) ∧
        1 ≤ (M:ℝ)/↑(k*(u.1^u.2):ℕ)) →
      let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
      let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
      let R := k.primeFactors\primesTo U
      let E := (H+1)*(∑ p ∈ R, 1/(p:ℝ))+(R.card:ℝ)
      let μ := ∑ u ∈ Q, 1/((u.1^u.2:ℕ):ℝ)
      let T := (cappedActualExactBank s M k U).filter (fun b => ∀ u ∈ Q, ¬u.1^u.2 ∣ b)
      (1-ε-72*C*μ)*(H*Pu)-E ≤ (T.card:ℝ) ∧ (T.card:ℝ) ≤ (1+ε)*(H*Pu) := by
  let c := 5*exp (9/10:ℝ)
  let N := (log c-log (ε/2))/90
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  have et := tendsto_log_atTop.comp dt
  filter_upwards [dt.eventually_ge_atTop (1:ℝ), et.eventually_ge_atTop N,
    capped_actual_adaptive_bank_geometry, capped_actual_adaptive_short_loss (ε/2) (half_pos ep)]
    with M hd hn geom short
  intro A range lower s k Q kp H U HH qdata Pu C R E μ T
  let ell := cappedAdaptiveEll M A
  let Hstar := cappedAdaptiveHStar M A
  let α := c*exp (-90*ell)
  obtain ⟨hu,lu,e21,h16,len,uh,sh⟩ := geom A range lower H HH
  have pn : (0:ℝ)≤Pu := prod_nonneg (fun p hp => by
    have pp : p.Prime := (mem_filter.mp hp).2
    have p1 : (1:ℝ)≤p := by exact_mod_cast pp.one_lt.le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr p1))
  have mass0 : 0≤H*Pu := mul_nonneg (by linarith only [h16]) pn
  have ellN : N≤ell := hn.trans (log_le_log (zero_lt_one.trans_le hd) (le_max_right _ _))
  have cp : 0<c := by dsimp [c]; positivity
  have αsmall : α≤ε/2 := by
    rw [show α=exp (log c-90*ell) by dsimp [α]; rw [sub_eq_add_neg,exp_add,exp_log cp, neg_mul],
      ← exp_log (half_pos ep)]
    exact exp_le_exp.mpr (by dsimp only [N] at ellN; linarith only [ellN])
  have lowerBound := capped_actual_forbidden_bank_lower s M k U ell Hstar Q kp hu lu e21 len qdata h16 uh sh
  have shortBound := short A range lower H HH
  have longBound := (capped_actual_exact_bank_bounds s M k U ell kp hu lu e21 len).2
  have sieveBudget := mul_le_mul_of_nonneg_right αsmall mass0
  have subsetBank : T⊆cappedActualExactBank s M k U := filter_subset _ _
  have subCard : (T.card:ℝ)≤(cappedActualExactBank s M k U).card :=
    by exact_mod_cast card_le_card subsetBank
  let J := Nat.log 2 ⌊Hstar⌋₊
  let P := 6+2*log 4+16/log 2
  let expense := 12*P*H/log H+(576*P*H/log H)*((1+log (J:ℝ))/log 2+(J:ℝ)/log U)
  change expense ≤ ε/2*(H*Pu) at shortBound
  change (1-α)*(H*Pu)-E-72*C*(H*Pu)*μ-expense ≤ (T.card:ℝ) at lowerBound
  change ((cappedActualExactBank s M k U).card:ℝ) ≤ (1+α)*(H*Pu) at longBound
  constructor
  · refine le_trans ?_ lowerBound
    have pay := add_le_add shortBound sieveBudget
    apply sub_nonpos.mp
    rw [show (1-ε-72*C*μ)*(H*Pu)-E -
      ((1-α)*(H*Pu)-E-72*C*(H*Pu)*μ-expense) =
      (expense+α*(H*Pu))-(ε/2*(H*Pu)+ε/2*(H*Pu)) by ring]
    exact sub_nonpos.mpr pay
  · nlinarith only [subCard,longBound,sieveBudget,mul_nonneg ep.le mass0]

end
end Erdos708
