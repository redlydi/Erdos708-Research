import Erdos708.CappedAdaptivePoolSpeed

namespace Erdos708
open Finset Filter Real

theorem capped_regular_gap_finite (M n B ell t κ σ C : ℝ) (k : ℕ)
    (mp : 0 < M) (e1 : 1 ≤ ell) (bEq : B = exp ell)
    (nEq : n = M*exp (-t)) (κlow : 1/ell^2 ≤ κ)
    (sp : 0 < σ) (cn : 0 ≤ C) (k0 : 0 < k)
    (speed : 240*((k:ℝ)*ell) ≤ 3*t)
    (speed' : 240*((k:ℝ)*log k) ≤ 15*t)
    (small : 2*(σ+2)*C < σ*exp (t/2)) :
    (k.factorial:ℝ)*(σ+2)*C*n*B <
      σ*κ*(M/2)*(1/B/2)^(k+1) := by
  have ep : 0 < ell := by linarith
  have bp : 0 < B := bEq ▸ exp_pos ell
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr k0
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast k0
  have t80 : 80*ell ≤ t := by
    have hh := mul_le_mul_of_nonneg_right k1 ep.le
    linarith only [speed,hh]
  let a := (k:ℝ)*log k
  let b := ((k:ℝ)+1)*(ell+log 2)
  have l2 : log (2:ℝ) ≤ ell := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),e1]
  have bb : b ≤ 4*((k:ℝ)*ell) := by
    calc
      _ ≤ (2*(k:ℝ))*(2*ell) := by dsimp [b]; gcongr <;> linarith only [k1,l2]
      _ = _ := by ring
  have ab : a+b ≤ t/4 := by dsimp [a] at *; linarith only [speed,speed',bb,t80,ep]
  have fac : (k.factorial:ℝ) ≤ exp a := by
    have hh : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    rwa [show exp a = (k:ℝ)^k by
      dsimp [a]
      rw [exp_nat_mul,exp_log kp]] 
  have recip : (1/B/2)^(k+1) = exp (-b) := by
    dsimp [b]
    rw [show -(((k:ℝ)+1)*(ell+log 2)) =
      ((k+1:ℕ):ℝ)*(-(ell+log 2)) by push_cast; ring,exp_nat_mul,exp_neg,exp_add,
      exp_log (by norm_num : (0:ℝ)<2),← bEq]
    congr 1
    field_simp [bp.ne']
  have el2 : ell^2 ≤ exp (2*ell) := by
    have h : ell ≤ exp ell := by linarith only [add_one_le_exp ell]
    calc
      _ ≤ (exp ell)^2 := pow_le_pow_left₀ ep.le h 2
      _ = _ := by rw [sq,← exp_add]; (congr 1; ring)
  have E : exp a * exp (-t) * B * ell^2 * exp b ≤ exp (-(t/2)) := by
    calc
      _ ≤ exp a * exp (-t) * B * exp (2*ell) * exp b := by gcongr
      _ = exp (a-t+3*ell+b) := by rw [bEq,← exp_add,← exp_add,← exp_add,← exp_add]; (congr 1; ring)
      _ ≤ _ := exp_le_exp.mpr (by linarith only [ab,t80,ep])
  have cc : (0:ℝ) ≤ (σ+2)*C*M := by positivity
  have ss : (σ+2)*C*M*exp (-(t/2)) < σ*(M/2) := by
    have h := mul_lt_mul_of_pos_right small (show 0 < M*exp (-(t/2)) by positivity)
    have ee : exp (t/2)*exp (-(t/2)) = 1 := by rw [← exp_add]; simp
    have rhs : σ * exp (t/2) * (M * exp (-(t/2))) = σ*M := by
      calc
        _ = σ*M*(exp (t/2)*exp (-(t/2))) := by ring
        _ = _ := by rw [ee,mul_one]
    rw [rhs] at h
    linarith only [h]
  have hleft : (k.factorial:ℝ)*(σ+2)*C*n*B*ell^2*exp b < σ*(M/2) := by
    rw [nEq]
    calc
      _ ≤ exp a*(σ+2)*C*(M*exp (-t))*B*ell^2*exp b := by gcongr
      _ = ((σ+2)*C*M)*(exp a*exp (-t)*B*ell^2*exp b) := by ring
      _ < _ := (mul_le_mul_of_nonneg_left E cc).trans_lt ss
  have ellK : 1 ≤ ell^2*κ := by
    simpa [mul_comm] using (div_le_iff₀ (sq_pos_of_pos ep)).mp κlow
  have eeb : exp (-b)*exp b = 1 := by rw [← exp_add]; simp
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ ell^2*exp b by positivity)
  rw [recip]
  calc
    _ < σ*(M/2) := by (convert hleft using 1; ring)
    _ ≤ _ := by
      calc
        _ ≤ σ*(M/2)*(ell^2*κ) := by
          simpa using mul_le_mul_of_nonneg_left ellK (by positivity : 0 ≤ σ*(M/2))
        _ = _ := by
          calc
            _ = σ*κ*(M/2)*(ell^2*(exp (-b)*exp b)) := by rw [eeb]; ring
            _ = _ := by ring

theorem capped_eventual_regular_gap (σ C : ℝ) (sp : 0 < σ) (cn : 0 ≤ C) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      A.Nonempty →
      (240:ℝ)^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let B := cappedAdaptiveB M A
      let k := ⌈2/cappedAdaptiveKappa M A⌉₊
      (k.factorial:ℝ)*(σ+2)*C*(A.card:ℝ)*B <
        σ*cappedAdaptiveKappa M A*((M:ℝ)/2)*(cappedAdaptiveLambda M A/2)^(k+1) := by
  let D := 4*(σ+2)*C/σ
  have D0 : 0 ≤ D := by dsimp [D]; positivity
  have et : Tendsto (fun M : ℕ => log (log (log (M:ℝ)))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have dt : Tendsto (fun M : ℕ => log (log (M:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [dt.eventually_ge_atTop (1:ℝ),capped_eventual_prime_pool_speed 240 (by norm_num),
    capped_actual_adaptive_lower_scales 240 (by norm_num),
    et.eventually_ge_atTop (max 1 D), eventually_ge_atTop (2:ℕ)] with M d1 speed scales ed m2
  intro A ne high B k
  let t := cappedAdaptiveT M A
  let ell := cappedAdaptiveEll M A
  have m0 : (0:ℝ) < M := by exact_mod_cast (show 0<M by omega)
  have n0 : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have eqn : (A.card:ℝ) = M*exp (-t) := by
    dsimp [t,cappedAdaptiveT]
    rw [exp_neg,exp_log (div_pos m0 n0)]
    field_simp [m0.ne',n0.ne']
  have Dle : D ≤ t := by
    let x := log (log (log (M:ℝ)))
    have x1 : 1 ≤ x := (le_max_left _ _).trans ed
    have dX : D ≤ x := (le_max_right _ _).trans ed
    have xSq : x ≤ x^2 := by nlinarith only [mul_nonneg (by linarith : 0≤x) (sub_nonneg.mpr x1)]
    exact dX.trans (xSq.trans (by change 240^2*x^2 ≤ t at high; nlinarith only [high,sq_nonneg x]))
  have small : 2*(σ+2)*C < σ*exp (t/2) := by
    have hh := mul_le_mul_of_nonneg_right Dle sp.le
    have eq : D*σ = 4*(σ+2)*C := by dsimp [D]; field_simp
    rw [eq] at hh
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (t/2)) sp.le
    nlinarith only [h,hh,sp]
  obtain ⟨k0,_,s1,s2⟩ := speed A high
  obtain ⟨rf,ki,_⟩ := scales A high
  have ef : cappedAdaptiveF M A ≤ ell := min_le_left _ _
  have ell1 : 1 ≤ ell := (by norm_num : (1:ℝ) ≤ 240).trans (rf.trans ef)
  have B0 : 0 < B := (zero_lt_one.trans_le d1).trans_le (le_max_right _ _)
  have bEq : B = exp ell := (exp_log B0).symm
  exact capped_regular_gap_finite M A.card B ell t (cappedAdaptiveKappa M A) σ C k
    m0 ell1 bEq eqn ki sp cn k0 s1 s2 small

end Erdos708

