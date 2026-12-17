import Erdos708.CappedAdaptivePoolSpeed
import Erdos708.CappedAdaptivePoolProductCap

namespace Erdos708
open Finset Filter Real Asymptotics
noncomputable section

/-- The gap between the k-fold slice main term and the two
product-count floor errors in §5 (10), at the actual parameters. -/
theorem capped_prime_pool_adaptive_main_dominates :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (60:ℝ)^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let k := ⌈2/cappedAdaptiveKappa M A⌉₊
      let t := cappedAdaptiveT M A
      ∀ a : ℝ, exp (-t/(4*(k:ℝ)))≤a →
        (1/2)*((M:ℝ)*a^k/(k.factorial:ℝ))-
          (k+2:ℝ)*(M:ℝ)^(3/5:ℝ) ≥ (1/4)*((M:ℝ)*exp (-t/2)) := by
  have mt := tendsto_natCast_atTop_atTop (R:=ℝ)
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop := tendsto_log_atTop.comp mt
  have dt := tendsto_log_atTop.comp lt
  have small := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1/10 by norm_num)).bound
    (show (0:ℝ)<1/6 by norm_num)
  have pow10 := (tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).comp mt
  have pow15 := (tendsto_rpow_atTop (show (0:ℝ)<3/20 by norm_num)).comp mt
  filter_upwards [eventually_ge_atTop (2:ℕ),dt.eventually_ge_atTop 20, mt.eventually small,
    pow10.eventually_ge_atTop (4:ℝ),pow15.eventually_ge_atTop (4:ℝ),
    capped_eventual_prime_pool_speed 60 (by norm_num)] with M hm d20 sm h10 h15 speed
  intro A range lower k t a ha
  let L := log (M:ℝ)
  let D := log L
  let B := cappedAdaptiveB M A
  let ell := cappedAdaptiveEll M A
  change 20≤D at d20
  have m1 : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  have mr : (0:ℝ)<M := zero_lt_one.trans_le m1
  have lp : 0<L := log_pos (by exact_mod_cast (show 1<M by omega))
  have Dp : 0<D := (by norm_num : (0:ℝ)<20).trans_le d20
  have Dle : D≤L := by linarith only [log_le_sub_one_of_pos lp]
  have Bp : 0<B := Dp.trans_le (le_max_right _ _)
  have Bl : B≤L := max_le (range.trans (by linarith only [lp])) Dle
  have ellD : ell≤D := log_le_log Bp Bl
  have ellp : 0≤ell := log_nonneg ((show (1:ℝ)≤D by linarith only [d20]).trans (le_max_right _ _))
  obtain ⟨k0,bk,_,kl⟩ := speed A lower
  have kp : (0:ℝ)<k := Nat.cast_pos.mpr k0
  have fp : (0:ℝ)<k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ap : 0<a := (exp_pos _).trans_le ha
  have logk : (k:ℝ)*log (k:ℝ)≤t/4 := by
    change 60*((k:ℝ)*log (k:ℝ))≤15*t at kl
    linarith only [kl]
  have tl : t≤(3/10:ℝ)*L := range
  have fact : (k.factorial:ℝ)≤exp (t/4) := calc
    _ ≤ (k:ℝ)^k := by exact_mod_cast k.factorial_le_pow
    _ = exp ((k:ℝ)*log (k:ℝ)) := by rw [exp_nat_mul,exp_log kp]
    _ ≤ _ := exp_le_exp.mpr logk
  have mass : exp (-t/4) ≤ a^k := by
    have pow := pow_le_pow_left₀ (exp_pos _).le ha k
    rw [← exp_nat_mul] at pow
    have ex : (k:ℝ)*(-t/(4*(k:ℝ))) = -t/4 := by field_simp [kp.ne']; ring
    rwa [ex] at pow
  have main : (M:ℝ)*exp (-t/2)≤(M:ℝ)*a^k/(k.factorial:ℝ) := by
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_left ?_ mr.le
    apply (le_div_iff₀ fp).mpr
    calc
      exp (-t/2)*(k.factorial:ℝ) ≤ exp (-t/2)*exp (t/4) :=
        mul_le_mul_of_nonneg_left fact (exp_pos _).le
      _ = exp (-t/4) := by rw [← exp_add]; congr 1 <;> ring
      _ ≤ _ := mass
  have ell2 := pow_le_pow_left₀ ellp ellD 2
  have DL2 := pow_le_pow_left₀ Dp.le Dle 2
  have Lpow : L^2≤(1/6:ℝ)*(M:ℝ)^(1/10:ℝ) := by
    change ‖L^(2:ℝ)‖ ≤ (1/6:ℝ)*‖(M:ℝ)^(1/10:ℝ)‖ at sm
    simpa only [rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg L),
      abs_of_nonneg (rpow_nonneg mr.le _)] using sm
  have kb : (k+2:ℝ)≤(M:ℝ)^(1/10:ℝ) := by
    change (k:ℝ)≤3*ell^2 at bk
    change 4≤(M:ℝ)^(1/10:ℝ) at h10
    linarith only [bk,ell2,DL2,Lpow,h10]
  have err1 : (k+2:ℝ)*(M:ℝ)^(3/5:ℝ)≤(M:ℝ)^(7/10:ℝ) := calc
    _ ≤ (M:ℝ)^(1/10:ℝ)*(M:ℝ)^(3/5:ℝ) := mul_le_mul_of_nonneg_right kb (rpow_nonneg mr.le _)
    _ = _ := by rw [← rpow_add mr]; norm_num
  have err2 : (4:ℝ)*(M:ℝ)^(7/10:ℝ)≤(M:ℝ)*exp (-t/2) := calc
    _ ≤ (M:ℝ)^(3/20:ℝ)*(M:ℝ)^(7/10:ℝ) :=
      mul_le_mul_of_nonneg_right h15 (rpow_nonneg mr.le _)
    _ = exp (L*((3/20:ℝ)+7/10)) := by rw [← rpow_add mr,rpow_def_of_pos mr]
    _ = exp (L+(-(3/20:ℝ)*L)) := by congr 1 <;> ring
    _ = (M:ℝ)*exp (-(3/20:ℝ)*L) := by
      rw [exp_add, show exp L=(M:ℝ) from exp_log mr]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [tl])) mr.le
  linarith only [err1,err2,main]

end
end Erdos708
