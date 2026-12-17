import Erdos708.CappedActualLowRankNormalized
import Erdos708.CappedActualAdaptive

namespace Erdos708
open Real Filter Finset
open scoped Topology
noncomputable section

theorem capped_low_rank_weight_eventually (D : ℝ) (Dn : 0 ≤ D) :
    ∀ᶠ x : ℝ in atTop, ∀ (r : ℕ) (μ : ℝ), 0 < r → (r:ℝ) ≤ D*log x →
      0 ≤ μ → μ ≤ 15*x → (r:ℝ)*(1+μ)^r ≤ exp (x/4) := by
  have hh := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop (336*D)
  filter_upwards [eventually_ge_atTop (1:ℝ),hh] with x hx hlarge r μ rp rr μn μb
  have x0 : 0 < x := by linarith
  have r0 : 0 < (r:ℝ) := Nat.cast_pos.mpr rp
  have x4 : 1 ≤ x^(1/4:ℝ) := by
    simpa only [rpow_zero] using (rpow_le_rpow_of_exponent_le hx (by norm_num : (0:ℝ)≤1/4))
  have lg : log x ≤ 4*x^(1/4:ℝ) := by
    have H := log_le_self (rpow_nonneg x0.le (1/4:ℝ))
    rw [log_rpow x0] at H
    linarith
  have mu : log (1+μ) ≤ 20*x^(1/4:ℝ) := by
    have H := log_le_log (by linarith : 0<1+μ) (by linarith : 1+μ≤16*x)
    rw [log_mul (by norm_num : (16:ℝ)≠0) x0.ne'] at H
    have h := log_le_self (by norm_num : (0:ℝ)≤16)
    linarith only [H,h,lg,x4]
  have r4 : (r:ℝ) ≤ 4*D*x^(1/4:ℝ) := rr.trans (by
    have H := mul_le_mul_of_nonneg_left lg Dn; linarith)
  have xhalf : x^(1/4:ℝ)*x^(1/4:ℝ)=x^(1/2:ℝ) := by
    rw [←rpow_add x0,show (1/4:ℝ)+1/4=1/2 by norm_num]
  have half1 : x^(1/4:ℝ) ≤ x^(1/2:ℝ) := rpow_le_rpow_of_exponent_le hx (by norm_num)
  apply (log_le_log_iff (by positivity) (exp_pos _)).mp
  rw [log_mul r0.ne' (pow_pos (by positivity : 0<1+μ) _).ne',log_pow,log_exp]
  calc
    _ ≤ 84*D*x^(1/2:ℝ) := by
      have H := mul_le_mul r4 mu (log_nonneg (by linarith : 1≤1+μ))
        (by positivity : 0≤4*D*x^(1/4:ℝ))
      have H' := mul_le_mul_of_nonneg_left half1 (by positivity : 0≤4*D)
      have hr := log_le_self r0.le
      nlinarith only [H,H',hr,r4,xhalf,congrArg (fun z : ℝ => 80*D*z) xhalf]
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_right hlarge (rpow_nonneg x0.le (1/2:ℝ))
      have xx : x^(1/2:ℝ)*x^(1/2:ℝ)=x := by
        rw [←rpow_add x0,show (1/2:ℝ)+1/2=1 by norm_num,rpow_one]
      have h := mul_nonneg Dn (rpow_nonneg x0.le (1/2:ℝ))
      nlinarith only [H,xx,h]


theorem capped_actual_low_rank_coefficient_eventually (D k ε : ℝ)
    (Dn : 0 ≤ D) (_kn : 0 ≤ k) (ep : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      ∀ (r : ℕ) (μ : ℝ), 0<r → (r:ℝ) ≤ D*log (cappedAdaptiveEll M A) →
      0 ≤ μ → μ ≤ 15*cappedAdaptiveEll M A →
      let x := cappedAdaptiveEll M A
      let K := 6+2*log 4+16/log 2
      let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
      C*(cappedAdaptiveV M A/log (M:ℝ))*(30+60*(r:ℝ)*(1+μ)^r*K*exp 1) ≤ ε*x^(-k) := by
  let K := 6+2*log 4+16/log 2
  let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
  have K0 : 0 ≤ K := by
    have := log_nonneg (by norm_num : (1:ℝ)≤4)
    have := log_pos (by norm_num : (1:ℝ)<2)
    dsimp [K]; positivity
  have C0 : 0 < C := exp_pos _
  let F := C*(30+60*K*exp 1)
  have Fn : 0 ≤ F := by dsimp [F]; positivity
  have h := (tendsto_exp_mul_div_rpow_atTop k (1/4) (by norm_num)).eventually_ge_atTop (F/ε)
  obtain ⟨X,hX⟩ := eventually_atTop.mp (h.and (capped_low_rank_weight_eventually D Dn))
  have lm : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(tendsto_log_atTop.comp lm).eventually_ge_atTop (exp (max X 1)),
    capped_actual_adaptive_V_subpower (1/2) (by norm_num) (by norm_num)] with M hM hv
  intro A hrange r μ rp rr μn μb x K' C'
  let B := cappedAdaptiveB M A
  have hb : exp (max X 1) ≤ B := hM.trans (le_max_right _ _)
  have B0 : 0 < B := (exp_pos _).trans_le hb
  have xx : max X 1 ≤ x := (le_log_iff_exp_le B0).mpr hb
  have xp : 0 < x := zero_lt_one.trans_le ((le_max_right _ _).trans xx)
  obtain ⟨limit,weight⟩ := hX x ((le_max_left _ _).trans xx)
  have v := hv A hrange
  rw [show (1/2:ℝ)-1 = -1/2 by norm_num,rpow_def_of_pos B0] at v
  have vv : cappedAdaptiveV M A/log (M:ℝ) ≤ exp (-x/2) := v.trans_eq (by congr 1; change log B * (-1/2)= - log B /2; ring)
  have W := weight r μ rp rr μn μb
  have e1 : 1 ≤ exp (x/4) := by rw [← exp_zero]; exact exp_le_exp.mpr (by positivity)
  have comb : 30+60*(r:ℝ)*(1+μ)^r*K*exp 1 ≤ (30+60*K*exp 1)*exp (x/4) := by
    have H := mul_le_mul_of_nonneg_right W (show 0≤60*K*exp 1 by positivity)
    linarith only [H,mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ)≤30)]
  change C*(cappedAdaptiveV M A/log (M:ℝ))*(30+60*(r:ℝ)*(1+μ)^r*K*exp 1) ≤ _
  calc
    _ ≤ C*exp (-x/2)*((30+60*K*exp 1)*exp (x/4)) := by gcongr
    _ = F*exp (-x/4) := by
      dsimp [F]
      rw [show C*exp (-x/2)*((30+60*K*exp 1)*exp (x/4)) =
        C*(30+60*K*exp 1)*(exp (-x/2)*exp (x/4)) by ring,←exp_add]
      congr 2
      ring
    _ ≤ _ := by
      change F/ε ≤ exp ((1/4:ℝ)*x)/x^k at limit
      rw [show -x/4 = -(x/4) by ring,exp_neg,rpow_neg xp.le]
      have h := (div_le_div_iff₀ ep (rpow_pos_of_pos xp k)).mp limit
      rw [show (1/4:ℝ)*x=x/4 by ring] at h
      rw [←div_eq_mul_inv,←div_eq_mul_inv]
      exact (div_le_div_iff₀ (exp_pos _) (rpow_pos_of_pos xp k)).mpr (by simpa only [mul_comm] using h)


theorem capped_actual_low_rank_cofactor_uniform (D k ε : ℝ)
    (Dn : 0 ≤ D) (_kn : 0 ≤ k) (ep : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      ∀ (S : Finset ℕ) (P : Finset (ℕ×ℕ)) (h d U r : ℕ),
      0<h → 0<d → 2≤U → 0<r →
      (M:ℝ)^(1/15:ℝ) ≤ (M:ℝ)/↑(h*d) →
      2 ≤ log (M:ℝ)/(30*(r:ℝ)) →
      log (U:ℝ)≤cappedAdaptiveV M A →
      (r:ℝ) ≤ D*log (cappedAdaptiveEll M A) →
      (∑ p ∈ P, 1/(cappedActualAtomValue p:ℝ)) ≤ 15*cappedAdaptiveEll M A →
      (∀ p ∈ P, p.1.Prime ∧ 0<p.2) →
      S⊆window 0 M →
      (∀ a ∈ S, h*d ∣ a ∧ ∃ F : Finset (ℕ×ℕ),
        F⊆P ∧ F.card≤r ∧ F.prod cappedActualAtomValue=a/(h*d)) →
      (S.card:ℝ) ≤ ε*(cappedAdaptiveEll M A)^(-k)*
        (((M:ℝ)/↑(h*d))*(∏ p ∈ primesTo U, (1-1/(p:ℝ)))) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    capped_actual_low_rank_coefficient_eventually D k ε Dn _kn ep] with M hm small
  intro A hA S P h d U r hp dp hu rp lng room logU rr μb pr src fac
  have μn : 0 ≤ ∑ p ∈ P, 1/(cappedActualAtomValue p:ℝ) := sum_nonneg (fun _ _ => by positivity)
  have f : 0 ≤ ((M:ℝ)/↑(h*d))*(∏ p ∈ primesTo U, (1-1/(p:ℝ))) := by
    refine mul_nonneg (by positivity) (prod_nonneg (fun p pp => ?_))
    have pp1 : p.Prime := ((mem_filter.mp pp).2)
    have h : (1:ℝ) ≤ p := by exact_mod_cast pp1.one_lt.le
    exact sub_nonneg.mpr (by simpa only [div_one] using one_div_le_one_div_of_le zero_lt_one h)
  exact (capped_actual_low_rank_cofactor_normalized S P M h d U r
    (cappedAdaptiveV M A) (by omega) hp dp hu rp lng room logU pr src fac).trans
    (mul_le_mul_of_nonneg_right (small A hA r _ rp rr μn μb) f)

end
end Erdos708

