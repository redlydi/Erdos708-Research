import Erdos708.CappedActualAdaptive

namespace Erdos708
open Finset Filter Real Asymptotics
noncomputable section

/-- Under the source's lower-speed threshold, any (Hge P_0)
also meets the dyadic and relative-sieve length hypotheses. -/
theorem capped_actual_adaptive_bank_geometry :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ H : ℝ, cappedAdaptivePZero M A ≤ H →
      let U := cappedAdaptiveU M A
      let ell := cappedAdaptiveEll M A
      let Hstar := cappedAdaptiveHStar M A
      2≤U ∧ 20≤log (U:ℝ) ∧ 21≤ell ∧ 16≤H ∧
        exp (200*ell*log (U:ℝ)) ≤ H ∧ (U:ℝ)≤Hstar ∧ Hstar≤sqrt H := by
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  have et := tendsto_log_atTop.comp dt
  have small := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).bound
    (show 0<(1/64:ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ),dt.eventually_ge_atTop 20,et.eventually_ge_atTop 21,
    lt.eventually small, capped_actual_adaptive_lower_scales 1 le_rfl,
    capped_actual_adaptive_profile_separation (1/2) (by norm_num)]
    with M hm d20 e21 bound scales sep
  intro A range lower H HH U ell Hstar
  let L := log (M:ℝ)
  let D := log L
  change 20≤D at d20
  let B := cappedAdaptiveB M A
  let V := cappedAdaptiveV M A
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have lp : 0<L := log_pos (by exact_mod_cast (show 1<M by omega))
  have Dp : 0<D := lt_of_lt_of_le (by norm_num) d20
  have db : D≤B := le_max_right _ _
  have Bp : 0<B := Dp.trans_le db
  have Bl : B≤L := max_le (range.trans (by linarith only [lp]))
    (by linarith only [log_le_sub_one_of_pos lp])
  have ellD : ell≤D := log_le_log Bp Bl
  have ell21 : 21≤ell := e21.trans (log_le_log Dp db)
  have ellp : 0<ell := (by norm_num : (0:ℝ)<21).trans_le ell21
  have vl : 2*D≤V := le_max_left _ _
  have vp : 0<V := by linarith only [d20,vl]
  have Vtwo : 2≤V := by linarith only [d20,vl]
  have l2 : log (2:ℝ)≤1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have exp2 : (2:ℝ) ≤ exp (V/2) := calc
    (2:ℝ) = exp (log 2) := (exp_log (by norm_num)).symm
    _ ≤ _ := exp_le_exp.mpr (by linarith only [l2,Vtwo])
  have floorLow : exp (V/2) ≤ (U:ℝ) := by
    have r : exp (V/2) + 1 ≤ exp V := by
      conv_rhs => rw [show V=V/2+V/2 by ring,exp_add]
      nlinarith only [exp2]
    exact (le_sub_iff_add_le.mpr r).trans (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one (exp V)).le)
  have hu : 2≤U := by exact_mod_cast exp2.trans floorLow
  have upr : (0:ℝ)<U := Nat.cast_pos.mpr (by omega)
  have lUlow : V/2≤log (U:ℝ) := by
    simpa only [log_exp] using log_le_log (exp_pos _) floorLow
  have luV : log (U:ℝ)≤V := by
    simpa only [log_exp] using log_le_log upr (Nat.floor_le (exp_pos V).le)
  obtain ⟨_, kl, _⟩ := scales A (by simpa only [one_pow,one_mul] using lower)
  obtain ⟨_, p0, ratio⟩ := sep A range lower
  have H1 : 1<H := p0.trans_le HH
  have Hp : 0<H := zero_lt_one.trans H1
  have p0p : 0<cappedAdaptivePZero M A := zero_lt_one.trans p0
  have lP : 0<log (cappedAdaptivePZero M A) := log_pos p0
  have HL := log_le_log p0p HH
  have lengthlog : L/(4*ell^2)≤log H := by
    change log ((M:ℝ)^(cappedAdaptiveKappa M A/4)) ≤ log H at HL
    rw [log_rpow mr] at HL
    calc
      L/(4*ell^2)=((1/ell^2)/4)*L := by ring
      _ ≤ (cappedAdaptiveKappa M A/4)*L :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right kl (by norm_num)) lp.le
      _ ≤ log H := HL
  have q : D^2≤(1/64:ℝ)*L := by
    change ‖D^(2:ℝ)‖ ≤ (1/64:ℝ)*‖L^(1:ℝ)‖ at bound
    simpa only [rpow_two,rpow_one,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg D),abs_of_pos lp] using bound
  have ell2 := pow_le_pow_left₀ ellp.le ellD 2
  have Hlog16 : 16 ≤ log H := (by
    apply (le_div_iff₀ (by positivity : 0<4*ell^2)).mpr
    linarith only [ell2,q] : (16:ℝ)≤L/(4*ell^2)).trans lengthlog
  have H16 : 16≤H := by linarith only [Hlog16,log_le_sub_one_of_pos Hp]
  have hspos : 0<Hstar := rpow_pos_of_pos (exp_pos V) _
  have lHs : log Hstar=200*ell*V := by
    change log ((exp V)^(200*ell))=_
    rw [log_rpow (exp_pos V),log_exp]
  have hsSquare : Hstar≤sqrt H := by
    have scaled := (div_le_iff₀ lP).mp ratio
    apply (log_le_log_iff hspos (sqrt_pos.2 Hp)).mp
    rw [log_sqrt Hp.le]
    linarith only [scaled,HL]
  have hr : Hstar≤H := (by
    apply (log_le_log_iff hspos Hp).mp
    have scaled := (div_le_iff₀ lP).mp ratio
    linarith only [scaled,HL,lP] : Hstar≤H)
  have len : exp (200*ell*log (U:ℝ)) ≤ H := by
    refine le_trans ?_ hr
    rw [← exp_log hspos,lHs]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left luV (by positivity))
  have cutoff : (U:ℝ)≤Hstar := by
    refine (Nat.floor_le (exp_pos V).le).trans ?_
    apply (log_le_log_iff (exp_pos V) hspos).mp
    rw [log_exp,lHs]
    exact le_mul_of_one_le_left vp.le (by linarith only [ell21])
  exact ⟨hu,by linarith only [d20,vl,lUlow],ell21,H16,len,cutoff,hsSquare⟩

end
end Erdos708
