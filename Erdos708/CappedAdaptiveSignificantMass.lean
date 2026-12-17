import Erdos708.CappedSignificantMass
import Erdos708.CappedAdaptivePoolExclusion

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §5 (11): the checked first-prime exclusion and full-atom
geometric tail give the actual logarithmic significant mass. -/
theorem capped_actual_adaptive_significant_mass :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p ∈ primesTo M, 0≤z p ∧ z p≤1) →
      0≤objective A (window s M) (cappedActualLoad M z) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (60:ℝ)^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let ell := cappedAdaptiveEll M A
      cappedSignificantExternalMass M (cappedAdaptiveU M A) (cappedAdaptiveKappa M A) z
        ≤ log 8+2*log ell+10/log 2+2 := by
  have dt : Tendsto (fun M : ℕ => log (log (M:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (2:ℕ),dt.eventually_ge_atTop (1:ℝ),
    capped_actual_adaptive_bank_geometry,capped_actual_adaptive_lower_scales 60 (by norm_num),
    capped_actual_adaptive_V_budget 1 zero_lt_one,
    capped_actual_adaptive_small_prime_exclusion 1 zero_lt_one] with M hm d1 geom scales vol small
  intro s A z src ne pr good high lower ell
  let L := log (M:ℝ)
  let B := cappedAdaptiveB M A
  let κ := cappedAdaptiveKappa M A
  let U := cappedAdaptiveU M A
  let P₀ := cappedAdaptivePZero M A
  let V := cappedAdaptiveV M A
  have lp : 0<L := log_pos (by exact_mod_cast (show 1<M by omega))
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have lower1 : (log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A := by
    nlinarith only [lower,sq_nonneg (log (log (log (M:ℝ))))]
  have geom' := geom A high lower1 P₀ le_rfl
  have hu : 2≤U := geom'.1
  have um : U≤M := by
    have le : V≤L := (div_le_one lp).mp (vol A high)
    have ff : (U:ℝ)≤exp V := Nat.floor_le (exp_pos V).le
    have ru : (U:ℝ)≤(M:ℝ) := ff.trans (by simpa only [L,exp_log mr] using exp_le_exp.mpr le)
    exact_mod_cast ru
  have B1 : 1≤B := d1.trans (le_max_right _ _)
  have Bp : 0<B := zero_lt_one.trans_le B1
  obtain ⟨f60,kl,_⟩ := scales A lower
  have e1 : 1≤ell := (by norm_num : (1:ℝ)≤60).trans (f60.trans (min_le_left _ _))
  have f1 : 1≤cappedAdaptiveF M A := (by norm_num : (1:ℝ)≤60).trans f60
  have κp : 0<κ := div_pos zero_lt_one (mul_pos (zero_lt_one.trans_le e1) (zero_lt_one.trans_le f1))
  have κ1 : κ≤1 := (div_le_one (mul_pos (zero_lt_one.trans_le e1) (zero_lt_one.trans_le f1))).mpr
    (by simpa only [one_mul] using mul_le_mul e1 f1 zero_le_one (zero_lt_one.trans_le e1).le)
  have large : 4≤P₀ := (by norm_num : (4:ℝ)≤16).trans geom'.2.2.2.1
  let P := (primesTo M).filter (fun p : ℕ => U<p ∧ (p:ℝ)≤P₀ ∧ κ<z p)
  have sm : B*reciprocalMass P≤1 := (small s A z src ne pr good high lower).2
  have n : 0≤reciprocalMass P := sum_nonneg (fun _ _ => by positivity)
  have sm1 : reciprocalMass P≤1 :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right B1 n :
       reciprocalMass P≤B*reciprocalMass P).trans sm
  have h := capped_significant_external_mass M U κ ell 1 z (by omega) um (by omega)
    κp κ1 e1 kl large (fun p hp => (pr p hp).2) sm1
  have uInv : 1/(U:ℝ)≤1 := (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
    (by exact_mod_cast (show 1≤U by omega))
  exact h.trans (by linarith only [uInv])

end
end Erdos708
