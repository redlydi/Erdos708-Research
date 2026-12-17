import Erdos708.CappedAdaptiveUpperStripPayout
import Erdos708.CappedAdaptiveProfileSumming

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- The remaining universal fixed-profile payout premise. Every hypothesis
other than the profile statement is supplied by the adaptive survivors. -/
def CappedActualFixedProfilePremise (δ ε τ β : ℝ) : Prop :=
  ∃ Speed : ℝ, 1 ≤ Speed ∧
  ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
    A ⊆ window 0 M → A.Nonempty →
    (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
    0≤objective A (window s M) (cappedActualLoad M z) →
    cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
    Speed^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
    let U := cappedAdaptiveU M A
    let κ := cappedAdaptiveKappa M A
    let P := (primesTo M).filter (fun p : ℕ => U<p ∧ κ<z p)
    let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
    ∀ E ⊆ P, reciprocalMass E+1/(U:ℝ) ≤ β/(144*C) →
      (∀ (p r : ℕ) (L : List ℕ), p ∈ P\E → (∀ q ∈ L, q ∈ P\E ∧ q≤r) →
        p*L.prod*r≤M → z p+(L.map z).sum≤1+τ) →
      ∀ (h : ℕ) (T : Finset ℕ), T ⊆ A → 0<h → (M:ℝ)^(1/5:ℝ)≤(M:ℝ)/h →
      cappedActualLoad U z h<1 →
      let S b := cappedActualSignificantAtoms M U b κ z
      let Y b := cappedActualLoad U z h+(S b).sum (cappedActualAtomPrice z)
      (∀ b ∈ T, slowActualProfile U b=h ∧
        ¬cappedActualRareBad M U b κ (δ/4) z E ∧
        ((S b).filter (fun u => u.1 ∈ E ∨ u.2 ≠ 1)).card≤1 ∧
        U^4200≤(cappedActualExternalAtoms M U b\S b).prod cappedActualAtomValue ∧
        2+δ/2<Y b) →
      (∑ b∈T,max (Y b-2) 0)≤
        (∑ b∈(window s M).filter (fun b => cappedAdaptiveSmoothPart U b=h),
          max (cappedActualLoad M z b-1) 0)+ε*(T.card:ℝ)

/-- The adaptive cutoff makes the square-marker tail negligible uniformly
in all allowed A, without requiring the lower speed condition. -/
theorem capped_actual_adaptive_inv_U_eventually (η : ℝ) (hp : 0<η) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      1/(cappedAdaptiveU M A:ℝ)≤η := by
  have Lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Lt.eventually_ge_atTop (1/η+1),capped_actual_adaptive_scales]
    with M large scales
  intro A hi
  let U := cappedAdaptiveU M A
  have hL : 1≤log (M:ℝ) := (le_add_of_nonneg_left (show 0≤1/η by positivity)).trans large
  have sq : log (M:ℝ) ≤ (log (M:ℝ))^2 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hL (by decide : 1≤2))
  have bound : 1/η+1 ≤ exp (cappedAdaptiveV M A) := large.trans
    (sq.trans (scales A hi).1)
  have f : exp (cappedAdaptiveV M A) < (U:ℝ)+1 := Nat.lt_floor_add_one _
  have ge : 1/η ≤ (U:ℝ) := by linarith
  have up : 0<(U:ℝ) := (by positivity : 0<1/η).trans_le ge
  apply (div_le_iff₀ up).mpr
  simpa only [mul_comm] using (div_le_iff₀ hp).mp ge

/-- Assemble the kept-source charge, sum over distinct actual h profiles,
and apply the checked capped adaptive upper-strip bookkeeping. -/
theorem capped_actual_adaptive_upper_driver (δ ε τ β : ℝ)
    (dp : 0<δ) (du : δ≤1) (ep : 0<ε) (tp : 0<τ) (tu : τ≤1) (bp : 0<β)
    (profiles : CappedActualFixedProfilePremise δ ε τ β) :
    ∃ Speed : ℝ, 1≤Speed ∧
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      Speed^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      objective A (window s M) (cappedActualLoad M z)≤(2+δ+4*ε)*(A.card:ℝ) := by
  classical
  let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
  let η := β/(288*C)
  have ηp : 0<η := by positivity
  obtain ⟨Sp,Sp1,pay⟩ := profiles
  obtain ⟨Sr,Sr1,keep⟩ := capped_actual_adaptive_rare_survivors δ ε τ η dp du ep tp tu ηp
  let Speed := max Sp Sr
  have Speed1 : 1≤Speed := Sp1.trans (le_max_left _ _)
  refine ⟨Speed,Speed1,?_⟩
  filter_upwards [pay,keep,capped_actual_adaptive_dual_from_kept_payment δ ε dp ep,
    capped_actual_adaptive_inv_U_eventually η ηp,capped_actual_adaptive_V_budget 1 zero_lt_one,
    eventually_ge_atTop (2:ℕ)] with M pay keep payout inv vol hm
  intro s A z src ne pr high lower
  by_cases good : 0≤objective A (window s M) (cappedActualLoad M z)
  · have thresh (L : ℝ) (Ln : 0≤L) (Le : L≤Speed) :
        L^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Ln Le 2) (sq_nonneg _)).trans lower
    have lowp := thresh Sp (zero_le_one.trans Sp1) (le_max_left _ _)
    have lowr := thresh Sr (zero_le_one.trans Sr1) (le_max_right _ _)
    have low1 : (log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A := by
      simpa only [one_pow,one_mul] using thresh 1 zero_le_one Speed1
    let B := cappedAdaptiveB M A
    let U := cappedAdaptiveU M A
    let κ := cappedAdaptiveKappa M A
    let X := cappedActualLoad M z
    let f := cappedAdaptiveSmoothPart U
    let core b := cappedActualLoad U z (f b)
    let Y b := core b +(cappedActualSignificantAtoms M U b κ z).sum (cappedActualAtomPrice z)
    let R := A.filter (fun a => cappedAdaptiveOmega M a≤cappedAdaptiveRankConstant*B ∧
      (f a:ℝ)≤exp ((4/5:ℝ)*log (M:ℝ)))
    let T := R.filter (fun b => core b<1 ∧ 2+δ<X b)
    let P := (primesTo M).filter (fun p : ℕ => U<p ∧ κ<z p)
    have mpos : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
    have ml : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M by omega))
    have Um : U≤M := by
      have vv := (div_le_one ml).mp (vol A high)
      have uf : (U:ℝ)≤exp (log (M:ℝ)) :=
        (Nat.floor_le (exp_pos (cappedAdaptiveV M A)).le).trans (exp_le_exp.mpr vv)
      rw [exp_log mpos] at uf
      exact_mod_cast uf
    have hEq (b : ℕ) (bp : 0<b) : slowActualProfile U b=f b :=
      capped_actual_profile_eq_smooth U b bp
    have cor (b : ℕ) (bp : 0<b) : X (slowActualProfile U b)=core b := by
      rw [hEq b bp]
      exact capped_actual_smooth_profile_load_equal M U b Um z
    have ts : T⊆A := (filter_subset _ _).trans (filter_subset _ _)
    have Tdata (b : ℕ) (hb : b∈T) :
        cappedAdaptiveOmega M b≤cappedAdaptiveRankConstant*B ∧
        (M:ℝ)^(1/5:ℝ)≤(M:ℝ)/(slowActualProfile U b:ℝ) ∧
        cappedActualLoad M z (slowActualProfile U b)<1 ∧ 2+δ<X b := by
      obtain ⟨br,un,over⟩ := mem_filter.mp hb
      obtain ⟨_,om,smooth⟩ := mem_filter.mp br
      have bp := (mem_Ioc.mp (src (ts hb))).1
      refine ⟨om,?_,(cor b bp).trans_lt un,over⟩
      rw [hEq b bp]
      have hp : (0:ℝ)<f b := by
        have h := (slowActualProfile_spec U b bp).1
        rw [hEq b bp] at h
        exact_mod_cast h
      have sm : (f b:ℝ) ≤ (M:ℝ)^(4/5:ℝ) := by
        rw [Real.rpow_def_of_pos mpos,mul_comm]
        exact smooth
      apply (le_div_iff₀ hp).mpr
      calc
        _ ≤ (M:ℝ)^(1/5:ℝ)*(M:ℝ)^(4/5:ℝ) :=
          mul_le_mul_of_nonneg_left sm (Real.rpow_nonneg mpos.le _)
        _ = _ := by rw [← Real.rpow_add mpos,show (1/5:ℝ)+4/5=1 by norm_num,Real.rpow_one]
    obtain ⟨E,Es,Em,regular,survive⟩ := keep s A z src ne pr good high lowr
    obtain ⟨V,vt,lost,ready⟩ := survive T ts Tdata
    have vs : V⊆A := vt.trans ts
    have marker : reciprocalMass E+1/(U:ℝ) ≤ β/(144*C) := by
      have combine := add_le_add (Em.trans (min_le_left _ _)) (inv A high)
      refine combine.trans_eq ?_
      dsimp [η]
      ring
    have unsat (b : ℕ) (hb : b∈V) : core b<1 := (mem_filter.mp (vt hb)).2.1
    have sig (b : ℕ) (hb : b∈V) : X b≤Y b+δ/2 := by
      have a := (ready b hb).2.2.2.2
      have bp := (mem_Ioc.mp (src (vs hb))).1
      change X b≤X (slowActualProfile U b)+(cappedActualSignificantAtoms M U b κ z).sum (cappedActualAtomPrice z)+δ/2 at a
      rw [cor b bp] at a
      exact a
    have allPaid := capped_actual_sum_profile_charges V s M U κ ε z Um unsat (by
      intro h hh
      obtain ⟨b,bv,hb⟩ := mem_image.mp hh
      have bpos := (mem_Ioc.mp (src (vs bv))).1
      change f b=h at hb
      have he : slowActualProfile U b=h := (hEq b bpos).trans hb
      have hp : 0<h := he ▸ (slowActualProfile_spec U b bpos).1
      have room := (Tdata b (vt bv)).2.1
      rw [he] at room
      have small : cappedActualLoad U z h<1 := by
        have r := unsat b bv
        change cappedActualLoad U z (f b)<1 at r
        rwa [hb] at r
      let F := V.filter (fun b => f b=h)
      have Fs : F⊆A := (filter_subset _ _).trans vs
      have p := pay s A z src ne pr good high lowp E Es marker regular h F Fs hp room small
      apply p
      intro a ha
      obtain ⟨av,profile⟩ := mem_filter.mp ha
      have ap := (mem_Ioc.mp (src (vs av))).1
      have ah : slowActualProfile U a=h := (hEq a ap).trans profile
      obtain ⟨notbad,one,slack,over,_⟩ := ready a av
      refine ⟨ah,notbad,one,slack,?_⟩
      change 2+δ/2<cappedActualLoad U z h+_
      change f a=h at profile
      rw [← profile]
      change 2+δ/2<core a+_
      rw [← cor a ap]
      exact over)
    apply payout s A z src ne pr high low1 V vt lost sig
    refine allPaid.trans ?_
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card vs)) ep.le) _
  · exact (le_of_not_ge good).trans (by positivity)

/-- Choose all fixed margins before taking the uniform limit in M.
The fixed-profile relative bank conversion spends 6β+τ=ε. -/
theorem capped_actual_adaptive_upper_from_profiles
    (profiles : ∀ a : ℝ, 0<a → a≤1 →
      CappedActualFixedProfilePremise a a (a/2) (a/12))
    (ε : ℝ) (ep : 0<ε) :
    ∃ Speed : ℝ, 1≤Speed ∧
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      Speed^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      objective A (window s M) (cappedActualLoad M z)≤(2+ε)*(A.card:ℝ) := by
  let a := min 1 (ε/5)
  have ap : 0<a := lt_min zero_lt_one (by positivity)
  have au : a≤1 := min_le_left _ _
  have ea : a≤ε/5 := min_le_right _ _
  obtain ⟨Speed,sp,step⟩ := capped_actual_adaptive_upper_driver a a (a/2) (a/12)
    ap au ap (by positivity) (by linarith) (by positivity) (profiles a ap au)
  refine ⟨Speed,sp,?_⟩
  filter_upwards [step] with M step
  intro s A z src ne pr range speed
  exact (step s A z src ne pr range speed).trans
    (mul_le_mul_of_nonneg_right (by linarith only [ea]) (Nat.cast_nonneg _))



end
end Erdos708

