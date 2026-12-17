import Erdos708.CappedActualAdaptive
import Erdos708.CappedActualShortRootBins

namespace Erdos708
open Real Filter

theorem capped_low_rank_short_long_pair_budget_with_density
    (ell D R L V A B K C P H Z E : ℝ)
    (e1 : 1 ≤ ell) (ln : 0 < L) (vn : 0 ≤ V)
    (dn : 0 ≤ D) (rn : 0 ≤ R) (rb : R ≤ D*log ell)
    (bn : 0 ≤ B) (kn : 0 ≤ K) (cn : 0 ≤ C)
    (pn : 0 ≤ P) (p1 : P ≤ 1) (hn : 0 ≤ H) (en : 0 ≤ E)
    (harm : H ≤ B*A) (adaptive : A*V/L ≤ 1) (an' : 0 ≤ A)
    (z0 : 0 < Z) (z : 1/Z ≤ 120*R/L) (ex : E ≤ B*ell^2)
    (sieve : 1 ≤ C*P*V) :
    (2*K/Z)*E*H ≤ 240*K*C*B^2*D*ell^3*P ∧
    C*(2:ℝ)^R*E+(2*K/Z)*E*H ≤
      (C*B+240*K*C*B^2*D)*ell^(D*log 2+3) := by
  have ep : 0 < ell := zero_lt_one.trans_le e1
  have lg : 0 ≤ log ell := log_nonneg e1
  have rlin : R ≤ D*ell := rb.trans (mul_le_mul_of_nonneg_left (log_le_self ep.le) dn)
  have pow : (2:ℝ)^R ≤ ell^(D*log 2) := by
    rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),rpow_def_of_pos ep]
    exact exp_le_exp.mpr (by
      have hh := mul_le_mul_of_nonneg_left rb (log_nonneg (by norm_num : (1:ℝ)≤2))
      nlinarith only [hh])
  have exp3 : ell^(D*log 2)*ell^2 ≤ ell^(D*log 2+3) := by
    rw [←rpow_two,←rpow_add ep]
    exact rpow_le_rpow_of_exponent_le e1 (by linarith)
  have p3 : ell^3 ≤ ell^(D*log 2+3) := by
    have d := mul_nonneg dn (log_nonneg (by norm_num : (1:ℝ)≤2))
    simpa only [rpow_natCast] using
      (rpow_le_rpow_of_exponent_le e1 (show ((3:ℕ):ℝ) ≤ D*log 2+3 by push_cast; linarith))
  have hs : (2*K/Z)*E*H ≤ 240*K*C*B^2*D*ell^3*P := by
    have HK : 0 ≤ 2*K := by positivity
    have ZK : 2*K/Z ≤ 2*K*(120*R/L) := by
      rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left z HK
    calc
      _ ≤ (2*K*(120*R/L))*(B*ell^2)*(B*A) := by gcongr
      _ = (240*K*B^2*ell^2*R)*(A/L) := by ring
      _ ≤ (240*K*B^2*ell^2*R)*(A/L)*(C*P*V) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left sieve
          (show 0≤(240*K*B^2*ell^2*R)*(A/L) by positivity)
      _ = (240*K*C*B^2*ell^2*R*P)*(A*V/L) := by ring
      _ ≤ (240*K*C*B^2*ell^2*R*P)*1 :=
        mul_le_mul_of_nonneg_left adaptive (by positivity)
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right rlin (show 0≤240*K*C*B^2*ell^2*P by positivity)
        nlinarith only [h]
  have hl : C*(2:ℝ)^R*E ≤ C*B*ell^(D*log 2+3) := by
    calc
      _ ≤ C*ell^(D*log 2)*(B*ell^2) := by gcongr
      _ = C*B*(ell^(D*log 2)*ell^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left exp3 (by positivity)
  have Hs := mul_le_mul (mul_le_mul_of_nonneg_left p3 (show 0≤240*K*C*B^2*D by positivity))
    p1 pn (by positivity : 0 ≤ 240*K*C*B^2*D*ell^(D*log 2+3))
  exact ⟨hs,by nlinarith only [hs,Hs,hl]⟩


theorem capped_low_rank_short_long_pair_budget
    (ell D R L V A B K C P H Z E : ℝ)
    (e1 : 1 ≤ ell) (ln : 0 < L) (vn : 0 ≤ V)
    (dn : 0 ≤ D) (rn : 0 ≤ R) (rb : R ≤ D*log ell)
    (bn : 0 ≤ B) (kn : 0 ≤ K) (cn : 0 ≤ C)
    (pn : 0 ≤ P) (p1 : P ≤ 1) (hn : 0 ≤ H) (en : 0 ≤ E)
    (harm : H ≤ B*A) (adaptive : A*V/L ≤ 1) (an' : 0 ≤ A)
    (z0 : 0 < Z) (z : 1/Z ≤ 120*R/L) (ex : E ≤ B*ell^2)
    (sieve : 1 ≤ C*P*V) :
    C*(2:ℝ)^R*E+(2*K/Z)*E*H ≤
      (C*B+240*K*C*B^2*D)*ell^(D*log 2+3) :=
  (capped_low_rank_short_long_pair_budget_with_density ell D R L V A B K C P H Z E
    e1 ln vn dn rn rb bn kn cn pn p1 hn en harm adaptive an' z0 z ex sieve).2

theorem capped_low_rank_room_eventually (D : ℝ) (Dn : 0 ≤ D) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      ∀ r : ℕ, 0<r → (r:ℝ) ≤ D*log (cappedAdaptiveEll M A) →
      2 ≤ log (M:ℝ)/(60*(r:ℝ)) := by
  have lm : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh := lm.eventually ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop (240*D))
  filter_upwards [lm.eventually_ge_atTop (exp 1),hh] with M hm he A hA r rp rb
  let L := log (M:ℝ)
  let B := cappedAdaptiveB M A
  let e := cappedAdaptiveEll M A
  have L0 : 0 < L := (exp_pos _).trans_le hm
  have l1 : 1 ≤ log L := (le_log_iff_exp_le L0).mpr hm
  have B0 : 0<B := zero_lt_one.trans_le (l1.trans (le_max_right _ _))
  have b : B ≤ L := max_le (hA.trans (by linarith)) (log_le_self L0.le)
  have eL : e ≤ log L := log_le_log B0 b
  have e0 : 0 ≤ e := log_nonneg (l1.trans (le_max_right _ _))
  have hln : log L ≤ 2*L^(1/2:ℝ) := by
    have H := log_le_self (rpow_nonneg L0.le (1/2:ℝ))
    rw [log_rpow L0] at H
    linarith
  have h := mul_le_mul_of_nonneg_left ((log_le_self e0).trans (eL.trans hln)) Dn
  have rr := rb.trans h
  have ss : L^(1/2:ℝ)*L^(1/2:ℝ)=L := by
    rw [←rpow_add L0,show (1/2:ℝ)+1/2=1 by norm_num,rpow_one]
  have h' := mul_le_mul_of_nonneg_right he (rpow_nonneg L0.le (1/2:ℝ))
  have r0 : 0 < (r:ℝ) := Nat.cast_pos.mpr rp
  exact (le_div_iff₀ (by positivity)).mpr (by nlinarith only [rr,h',ss])

end Erdos708


