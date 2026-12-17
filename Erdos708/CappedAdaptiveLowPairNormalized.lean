import Erdos708.CappedActualLowPairBudget
import Erdos708.CappedAdaptiveSignificantMass
import Erdos708.CappedAdaptiveBankGeometry

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §7: combine the long and short per-row factors from the compatible
intersection calculation, paying the actual sieve density in both. -/
theorem capped_actual_adaptive_low_pair_normalized (D : ℝ) (Dn : 0≤D) :
    ∃ Bp : ℝ, 0<Bp ∧
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let ell := cappedAdaptiveEll M A
      let U := cappedAdaptiveU M A
      let L := log (M:ℝ)
      let Pu := ∏ p∈primesTo U, (1-1/(p:ℝ))
      let K := 6+2*log 4+16/log 2
      ∀ (R Z : ℕ) (μ : ℝ), 1<Z → (R:ℝ)≤D*log ell →
      L/(120*(R:ℝ))≤log (Z:ℝ) → 0<R →
      μ≤log 8+2*log ell+10/log 2+2 →
      (72/log (U:ℝ))*(2:ℝ)^R*exp μ +
        (144/log 2)*(2*K/log (Z:ℝ))*exp μ*(1+log ((Nat.log 2 U:ℝ)+1)) ≤
        Pu*Bp*ell^(D*log 2+3) := by
  let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
  let K := 6+2*log 4+16/log 2
  let l2 := log (2:ℝ)
  let a := 2+log (1/l2+1)
  let Cs := log 8+10/l2+2
  let B := max (exp Cs) a
  let Bp := 72*C*B+(144/l2)*(240*K*C*B^2*D)
  have l2p : 0<l2 := log_pos (by norm_num)
  have l4p : 0<log (4:ℝ) := log_pos (by norm_num)
  have Cp : 0<C := exp_pos _
  have Kp : 0<K := by dsimp [K]; positivity
  have B0 : 0<B := (exp_pos _).trans_le (le_max_left _ _)
  have pos : 0<Bp := by dsimp [Bp]; positivity
  refine ⟨Bp,pos,?_⟩
  have Lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have Dt := tendsto_log_atTop.comp Lt
  filter_upwards [eventually_ge_atTop (2:ℕ),Dt.eventually_ge_atTop (2:ℝ),
    capped_actual_adaptive_scales,capped_actual_adaptive_V_budget 1 zero_lt_one,
    capped_actual_adaptive_bank_geometry,capped_actual_adaptive_log_power_budget 0 1 (by norm_num) zero_lt_one]
    with M hm d2 geom0 vbound geom dV
  intro A range lower ell U L Pu K' R Z μ z1 rbound zcut rp mulim
  let V := cappedAdaptiveV M A
  let A0 := log L
  let H := 1+log ((Nat.log 2 U:ℝ)+1)
  have mp : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have Lp : 0<L := log_pos (by exact_mod_cast (show 1<M by omega))
  change 2≤A0 at d2
  have A1 : 1≤A0 := (by norm_num : (1:ℝ)≤2).trans d2
  have L1 : 1≤L := by
    have := add_one_le_exp A0
    rw [show exp A0=L from exp_log Lp] at this
    linarith only [this,d2]
  obtain ⟨u2,ul,e21,_,_,_,_⟩ := geom A range lower (cappedAdaptivePZero M A) le_rfl
  have e1 : 1≤ell := (by norm_num : (1:ℝ)≤21).trans e21
  have ellp : 0<ell := zero_lt_one.trans_le e1
  have logUp : 0<log (U:ℝ) := by linarith only [ul]
  have Vle : V≤L := (div_le_one Lp).mp (vbound A range)
  have logUle : log (U:ℝ)≤V := by
    have up : (0:ℝ)<U := Nat.cast_pos.mpr (by omega)
    simpa only [log_exp] using log_le_log up (Nat.floor_le (exp_pos V).le)
  have Vp : 0<V := logUp.trans_le logUle
  have dsmall : A0*V/L≤1 := by simpa only [rpow_zero,one_mul] using dV A range
  have ul2 : (Nat.log 2 U:ℝ)*l2≤log (U:ℝ) := by
    have p : (2:ℝ)^Nat.log 2 U≤(U:ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show U≠0 by omega)
    have h := log_le_log (by positivity : 0<(2:ℝ)^Nat.log 2 U) p
    rw [log_pow] at h
    exact h
  have logBound : (Nat.log 2 U:ℝ)+1≤(1/l2+1)*L := by
    have h := (le_div_iff₀ l2p).mpr (ul2.trans (logUle.trans Vle))
    have v := add_le_add h L1
    rw [show (1/l2+1)*L=L/l2+L by ring]
    exact v
  have hf : H≤B*A0 := by
    have pp : (0:ℝ)<1/l2+1 := by positivity
    have h := log_le_log (show 0<(Nat.log 2 U:ℝ)+1 by positivity) logBound
    rw [log_mul pp.ne' Lp.ne'] at h
    have lg := log_nonneg (show (1:ℝ)≤1/l2+1 from le_add_of_nonneg_left (one_div_pos.mpr l2p).le)
    have p := mul_le_mul_of_nonneg_left A1 (show 0≤1+log (1/l2+1) by positivity)
    have bb : H≤a*A0 := by dsimp [H,a]; nlinarith only [h,p,A1,lg]
    exact bb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans A1))
  have hn : 0≤H := add_nonneg zero_le_one (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have Pu0 : 0≤Pu := prod_nonneg (fun p pp => by
    have pp' := (mem_filter.mp pp).2
    exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr pp'.pos)).mpr (by exact_mod_cast pp'.one_lt.le)))
  have Pu1 : Pu≤1 := prod_le_one (fun p pp => by
    have pp' := (mem_filter.mp pp).2
    exact sub_nonneg.mpr ((div_le_one (Nat.cast_pos.mpr pp'.pos)).mpr (by exact_mod_cast pp'.one_lt.le)))
    (fun _ _ => sub_le_self _ (by positivity))
  have mertens := prime_mertens_product_lower U u2
  change 1/log (U:ℝ)≤C*Pu at mertens
  have mulC : 1≤C*Pu*V := ((div_le_iff₀ logUp).mp mertens).trans
    (mul_le_mul_of_nonneg_left logUle (mul_nonneg Cp.le Pu0))
  have expμ : exp μ≤B*ell^2 := by
    have ex := mulim.trans_eq (show log 8+2*log ell+10/log 2+2=Cs+2*log ell by dsimp [Cs,l2]; ring)
    have h := exp_le_exp.mpr ex
    rw [exp_add,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log ellp] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg ell))
  have lZ : 0<log (Z:ℝ) := log_pos (by exact_mod_cast z1)
  have invZ : 1/log (Z:ℝ)≤120*(R:ℝ)/L := by
    have rr : 0<(R:ℝ) := Nat.cast_pos.mpr rp
    apply (div_le_div_iff₀ lZ Lp).mpr
    simpa only [one_mul,mul_comm (120*(R:ℝ))] using (div_le_iff₀ (show 0<120*(R:ℝ) by positivity)).mp zcut
  obtain ⟨short,_⟩ := capped_low_rank_short_long_pair_budget_with_density ell D R L V A0 B K C Pu H
    (log (Z:ℝ)) (exp μ) e1 Lp Vp.le Dn (Nat.cast_nonneg _) rbound B0.le Kp.le Cp.le Pu0 Pu1 hn
    (exp_pos _).le hf dsmall (zero_le_one.trans A1) lZ invZ expμ mulC
  have long : (72/log (U:ℝ))*(2:ℝ)^R*exp μ ≤
      (72*C*B)*Pu*ell^(D*log 2+3) := by
    have a1 := mul_le_mul_of_nonneg_left mertens (show 0≤(72:ℝ) by norm_num)
    have pow : (2:ℝ)^R≤ell^(D*log 2) := by
      rw [← rpow_natCast,rpow_def_of_pos (by norm_num : (0:ℝ)<2),rpow_def_of_pos ellp]
      exact exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_left rbound l2p.le
        nlinarith only [h])
    have b : ell^(D*log 2)*ell^2≤ell^(D*log 2+3) := by
      rw [← rpow_two,← rpow_add ellp]
      exact rpow_le_rpow_of_exponent_le e1 (by linarith)
    calc
      _ ≤ (72*(C*Pu))*ell^(D*log 2)*(B*ell^2) := by
        exact mul_le_mul (mul_le_mul (by simpa only [mul_one_div] using a1) pow
          (by positivity) (by positivity)) expμ (exp_pos _).le (by positivity)
      _ = (72*C*B)*Pu*(ell^(D*log 2)*ell^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left b (by positivity)
  have p3 : ell^3≤ell^(D*log 2+3) := by
    have cc := mul_nonneg Dn l2p.le
    simpa only [rpow_natCast] using
      (rpow_le_rpow_of_exponent_le e1 (show ((3:ℕ):ℝ)≤D*log 2+3 by push_cast; linarith))
  change (72/log (U:ℝ))*(2:ℝ)^R*exp μ+(144/l2)*(2*K/log Z)*exp μ*H≤_
  calc
    _ ≤ (72*C*B)*Pu*ell^(D*log 2+3)+(144/l2)*(240*K*C*B^2*D*ell^3*Pu) := by
      refine add_le_add long ?_
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left short (show 0≤144/l2 by positivity)
    _ ≤ (72*C*B)*Pu*ell^(D*log 2+3)+(144/l2)*(240*K*C*B^2*D*ell^(D*log 2+3)*Pu) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left p3 (by positivity)) Pu0) (by positivity)) _
    _ = _ := by dsimp [Bp]; ring

end
end Erdos708
