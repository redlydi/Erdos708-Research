import Erdos708.CappedActualShortBanks
import Erdos708.CappedActualAdaptive

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- At the actual adaptive cutoff the entire short-quotient expense is
uniformly negligible relative to the sieve density times the bank length. -/
theorem capped_actual_adaptive_short_loss (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ H : ℝ, cappedAdaptivePZero M A ≤ H →
      let U := cappedAdaptiveU M A
      let J := Nat.log 2 ⌊cappedAdaptiveHStar M A⌋₊
      let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
      let P := 6+2*log 4+16/log 2
      12*P*H/log H+(576*P*H/log H)*((1+log (J:ℝ))/log 2+(J:ℝ)/log U)
        ≤ ε*(H*Pu) := by
  let P : ℝ := 6+2*log 4+16/log 2
  let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
  let K := (48*P+2304*P*(log (400/log 2)+403)/log 2)*C
  have l2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have l4 : 0<log (4:ℝ) := log_pos (by norm_num)
  have l2u : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have pn : 0<P := by dsimp [P]; positivity
  have kn : 0≤log (400/log 2) := log_nonneg ((le_div_iff₀ l2).mpr (by linarith only [l2u]))
  have kp : 0<K := by dsimp [K,C]; positivity
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  filter_upwards [eventually_ge_atTop (2:ℕ),dt.eventually_ge_atTop 20,
    capped_actual_adaptive_V_budget 1 zero_lt_one,
    capped_actual_adaptive_lower_scales 1 le_rfl,
    capped_actual_adaptive_profile_separation 1 zero_lt_one,
    capped_actual_adaptive_log_power_budget 2 (ε/K) (by norm_num) (div_pos ep kp)]
    with M hm d20 VtoL lowerScale sep small
  change 20≤log (log (M:ℝ)) at d20
  intro A range lower H HH U J Pu P'
  let L := log (M:ℝ)
  let D := log L
  let B := cappedAdaptiveB M A
  let ell := cappedAdaptiveEll M A
  let V := cappedAdaptiveV M A
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have lp : 0<L := log_pos (by exact_mod_cast (show 1<M by omega))
  have Dp : 0<D := lt_of_lt_of_le (by norm_num) d20
  have db : D≤B := le_max_right _ _
  have Bp : 0<B := Dp.trans_le db
  have Bl : B≤L := max_le (range.trans (by linarith only [lp])) (by linarith only [log_le_sub_one_of_pos lp])
  have ellD : ell≤D := log_le_log Bp Bl
  have ⟨f1, kl, _⟩ := lowerScale A (by simpa only [one_pow,one_mul] using lower)
  have ell1 : 1≤ell := f1.trans (min_le_left _ _)
  have Vlower : 2*D≤V := le_max_left _ _
  have Vtwo : 2≤V := by linarith only [d20,Vlower]
  have Vp : 0<V := (by norm_num : (0:ℝ)<2).trans_le Vtwo
  have Vle : V≤L := (div_le_one lp).mp (VtoL A range)
  have Ule : (U:ℝ) ≤ exp V := Nat.floor_le (exp_pos V).le
  have exp2 : (2:ℝ) ≤ exp (V/2) := calc
    (2:ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
    _ ≤ _ := exp_le_exp.mpr (by linarith only [l2u,Vtwo])
  have floorLow : exp (V/2) ≤ (U:ℝ) := by
    have r : exp (V/2) + 1 ≤ exp V := by
      conv_rhs => rw [show V=V/2+V/2 by ring,exp_add]
      nlinarith only [exp2]
    exact (le_sub_iff_add_le.mpr r).trans (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one (exp V)).le)
  have hu : 2≤U := by
    exact_mod_cast exp2.trans floorLow
  have upr : (0:ℝ)<U := Nat.cast_pos.mpr (by omega)
  have lUlow : V/2≤log (U:ℝ) := by
    simpa only [log_exp] using log_le_log (exp_pos _) floorLow
  have lup : 0<log (U:ℝ) := (half_pos Vp).trans_le lUlow
  have luV : log (U:ℝ)≤V := by simpa only [log_exp] using log_le_log upr Ule
  have luD : log (log (U:ℝ)) ≤ D := log_le_log lup (luV.trans Vle)
  obtain ⟨_, p0, _⟩ := sep A range lower
  have H1 : 1<H := p0.trans_le HH
  have Hp : 0<H := zero_lt_one.trans H1
  have logH : 0<log H := log_pos H1
  have Hlong : L/(4*ell^2)≤log H := by
    have pp : 0<cappedAdaptivePZero M A := zero_lt_one.trans p0
    have le := log_le_log pp HH
    change log ((M:ℝ)^(cappedAdaptiveKappa M A/4)) ≤ log H at le
    rw [log_rpow mr] at le
    calc
      L/(4*ell^2)=((1/ell^2)/4)*L := by ring
      _ ≤ (cappedAdaptiveKappa M A/4)*L :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right kl (by norm_num)) lp.le
      _ ≤ log H := le
  have jbound : (J:ℝ)≤400*ell*log (U:ℝ)/log 2 := by
    have Hpos : 0<cappedAdaptiveHStar M A := rpow_pos_of_pos (exp_pos V) _
    have H1' : 1≤cappedAdaptiveHStar M A :=
      one_le_rpow (by simpa only [exp_zero] using exp_le_exp.mpr Vp.le) (by positivity)
    have jpos : 1≤⌊cappedAdaptiveHStar M A⌋₊ := Nat.le_floor (by simpa only [Nat.cast_one] using H1')
    have powJ : 2^J≤⌊cappedAdaptiveHStar M A⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have powJr : (2:ℝ)^J≤cappedAdaptiveHStar M A :=
      (by exact_mod_cast powJ : (2:ℝ)^J≤(⌊cappedAdaptiveHStar M A⌋₊:ℕ)).trans (Nat.floor_le Hpos.le)
    have lg := log_le_log (by positivity : 0<(2:ℝ)^J) powJr
    rw [log_pow] at lg
    change (J:ℝ)*log 2 ≤ log ((exp V)^(200*ell)) at lg
    rw [log_rpow (exp_pos V),log_exp] at lg
    apply (le_div_iff₀ l2).mpr
    have mul := mul_le_mul_of_nonneg_left lUlow (show 0≤400*ell by positivity)
    nlinarith only [lg,mul]
  have loss := capped_actual_short_loss_budget H V D L ell U J hu Hp logH lp ell1 ellD luV luD Hlong jbound
  have sm := small A range
  change ell^(2:ℝ)*D*V/L≤ε/K at sm
  rw [rpow_two] at sm
  have expSmall := (le_div_iff₀ kp).mp sm
  have Pu0 : 0≤Pu := prod_nonneg (fun p hp => by
    have pp : p.Prime := (mem_filter.mp hp).2
    have p1 : (1:ℝ)≤p := by exact_mod_cast pp.one_lt.le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr p1))
  apply loss.trans
  exact mul_le_mul_of_nonneg_right (by rwa [mul_comm] : K*(ell^2*D*V/L)≤ε) (mul_nonneg Hp.le Pu0)

end
end Erdos708
