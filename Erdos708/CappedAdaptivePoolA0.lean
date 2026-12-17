import Erdos708.CappedAdaptivePoolSpeed

namespace Erdos708
open Finset Filter Real

theorem capped_prime_pool_a0_finite (B L U ell t : ℝ) (k : ℕ)
    (b0 : 0 < B) (bl : B ≤ L) (ellEq : ell = log B)
    (u : L^2/2 ≤ U) (k0 : 0 < k) (kb : (k:ℝ) ≤ 3*ell^2)
    (speed : 24*((k:ℝ)*ell) ≤ 3*t) :
    B * max (exp (-t/(4*(k:ℝ)))) ((k:ℝ)^3/U) ≤
      max (1/B) (54*ell^6/B) := by
  have lp : 0 < L := b0.trans_le bl
  have up : 0 < U := (by positivity : 0 < L^2/2).trans_le u
  have kp : (0:ℝ) < k := Nat.cast_pos.mpr k0
  have ex : -t/(4*(k:ℝ)) ≤ -(2*ell) := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [speed]
  have e : B*exp (-(2*ell)) = 1/B := by
    rw [ellEq,exp_neg,show 2*log B = log B+log B by ring,exp_add,exp_log b0]
    field_simp [b0.ne']
  have hfirst := (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ex) b0.le).trans_eq e
  have b2u : B^2/2 ≤ U := by
    have hh := pow_le_pow_left₀ b0.le bl 2
    linarith only [hh,u]
  have k3 := pow_le_pow_left₀ kp.le kb 3
  have hsecond : B*((k:ℝ)^3/U) ≤ 54*ell^6/B := by
    calc
      _ ≤ B*((3*ell^2)^3/(B^2/2)) := by gcongr
      _ = _ := by field_simp [b0.ne']; ring
  rw [mul_max_of_nonneg _ _ b0.le]
  exact max_le_max hfirst hsecond

theorem capped_eventual_prime_pool_a0 (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      (24:ℝ)^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      let B := cappedAdaptiveB M A
      let k := ⌈2/cappedAdaptiveKappa M A⌉₊
      B*max (exp (-cappedAdaptiveT M A/(4*(k:ℝ))))
        ((k:ℝ)^3/(cappedAdaptiveU M A:ℝ)) ≤ ε := by
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  have small := (isLittleO_log_rpow_rpow_atTop 6 (by norm_num : (0:ℝ)<1)).bound
    (show 0<ε/54 by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp small
  filter_upwards [capped_eventual_prime_pool_speed 24 (by norm_num),
    capped_actual_adaptive_scales,lt.eventually_ge_atTop (2:ℝ),
    dt.eventually_ge_atTop (max 1 (max N (1/ε)))] with M speed scales l2 large
  intro A hlow hhigh B k
  let L := log (M:ℝ)
  let ell := cappedAdaptiveEll M A
  let U := cappedAdaptiveU M A
  have L0 : 0 < L := by dsimp [L]; linarith
  have DB : log L ≤ B := le_max_right _ _
  have B1 : 1 ≤ B := (le_max_left _ _).trans (large.trans DB)
  have B0 : 0 < B := by linarith
  have BL : B ≤ L := max_le (hhigh.trans (by dsimp [L]; linarith)) (log_le_self L0.le)
  have one : 1/B ≤ ε := by
    have z : 1/ε ≤ B := ((le_max_right _ _).trans ((le_max_right _ _).trans large)).trans DB
    exact (div_le_iff₀ B0).mpr (by
      have hh := (div_le_iff₀ ep).mp z
      simpa [mul_comm] using hh)
  have ell6 : ell^6 ≤ (ε/54)*B := by
    have z := hN B (((le_max_left _ _).trans ((le_max_right _ _).trans large)).trans DB)
    change ‖log B ^ (6:ℝ)‖ ≤ (ε/54)*‖B^(1:ℝ)‖ at z
    have ell0 : 0 ≤ ell := log_nonneg B1
    change ‖ell ^ (6:ℝ)‖ ≤ (ε/54)*‖B^(1:ℝ)‖ at z
    rw [show (6:ℝ) = ((6:ℕ):ℝ) by norm_num,Real.rpow_natCast, Real.rpow_one,
      Real.norm_of_nonneg (pow_nonneg ell0 _), Real.norm_of_nonneg B0.le] at z
    exact z
  have two : 54*ell^6/B ≤ ε := (div_le_iff₀ B0).mpr (by linarith only [ell6])
  have u : L^2/2 ≤ (U:ℝ) := by
    have z := (scales A hhigh).1
    have ff := (Nat.lt_floor_add_one (exp (cappedAdaptiveV M A))).le
    change exp (cappedAdaptiveV M A) ≤ (U:ℝ)+1 at ff
    have ll : 2 ≤ L^2 := by dsimp [L]; nlinarith only [l2,sq_nonneg (log (M:ℝ)-2)]
    linarith only [z,ff,ll]
  obtain ⟨k0,kb,ks,_⟩ := speed A hlow
  exact (capped_prime_pool_a0_finite B L U ell _ k B0 BL rfl u k0 kb ks).trans
    (max_le one two)

end Erdos708

