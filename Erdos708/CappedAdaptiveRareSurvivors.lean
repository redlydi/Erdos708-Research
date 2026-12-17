import Erdos708.CappedAdaptiveRankSurvivors
import Erdos708.CappedAdaptiveRareSeparation
import Erdos708.CappedAdaptiveRareQuantitative
import Erdos708.CappedActualSignificantReduction

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §8, using the same actual rare first-prime prefix set as (12).
The second clause is precisely the forbidden regular anchor (16)
outside one actual significant rare atom. -/
def cappedActualRareBad (M U b : ℕ) (κ σ : ℝ) (z : ℕ→ℝ) (E : Finset ℕ) : Prop :=
  let S := cappedActualSignificantAtoms M U b κ z
  let h := slowActualProfile U b
  let w := cappedActualAtomPrice z
  let c := cappedActualLoad M z h
  (∃ (e f : ℕ×ℕ), e∈S ∧ f∈S ∧ e≠f ∧
    (e.1∈E ∨ e.2≠1) ∧ (f.1∈E ∨ f.2≠1) ∧ 2+2*σ≤c+S.sum w) ∨
  (∃ (e : ℕ×ℕ) (D : Finset (ℕ×ℕ)) (q : ℕ×ℕ),
    e∈S ∧ (e.1∈E ∨ e.2≠1) ∧ D⊆S ∧ q∈D ∧
    (∀ a∈D, a.1∉E ∧ a.2=1) ∧ 1+σ≤c+D.sum w ∧
    h*U^4200*(D.prod cappedActualAtomValue)^2≤M*cappedActualAtomValue q)

/-- §§7–8 assembled: after removing a negligible full-price set, every
retained overloaded unsaturated row has the original ready-to-pay
properties, for one quantitative rare pool and its actual regular
second-maximum inequality. -/
theorem capped_actual_adaptive_rare_survivors
    (δ ε τ η : ℝ) (dp : 0<δ) (du : δ≤1) (ep : 0<ε)
    (tp : 0<τ) (tu : τ≤1) (ηp : 0<η) :
    ∃ Speed : ℝ, 1≤Speed ∧
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
      0≤objective A (window s M) (cappedActualLoad M z) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      Speed^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let B := cappedAdaptiveB M A
      let U := cappedAdaptiveU M A
      let κ := cappedAdaptiveKappa M A
      let ell := cappedAdaptiveEll M A
      let P := (primesTo M).filter (fun p : ℕ => U<p ∧ κ<z p)
      ∃ E⊆P, reciprocalMass E≤min η (5*ell^4/B) ∧
        (∀ (p r : ℕ) (L : List ℕ), p∈P\E →
          (∀ a∈L, a∈P\E ∧ a≤r) → p*L.prod*r≤M →
          z p+(L.map z).sum≤1+τ) ∧
        ∀ T : Finset ℕ, T⊆A →
        (∀ b∈T,
          let h := slowActualProfile U b
          cappedAdaptiveOmega M b≤cappedAdaptiveRankConstant*B ∧
          (M:ℝ)^(1/5:ℝ)≤(M:ℝ)/h ∧
          cappedActualLoad M z h<1 ∧ 2+δ<cappedActualLoad M z b) →
        ∃ V⊆T, (∑ b∈T\V,cappedActualLoad M z b)≤ε*(A.card:ℝ) ∧
          ∀ b∈V,
            let S := cappedActualSignificantAtoms M U b κ z
            let O := cappedActualExternalAtoms M U b
            let h := slowActualProfile U b
            let Y := cappedActualLoad M z h+S.sum (cappedActualAtomPrice z)
            ¬cappedActualRareBad M U b κ (δ/4) z E ∧
              ((S.filter (fun u => u.1∈E ∨ u.2≠1)).card≤1) ∧
              U^4200≤(O\S).prod cappedActualAtomValue ∧
              2+δ/2<Y ∧ cappedActualLoad M z b≤Y+δ/2 := by
  classical
  have ep2 : 0<ε/2 := half_pos ep
  obtain ⟨Speed₀,Full,Sig,s₁,fp,sg,survive⟩ :=
    capped_actual_adaptive_rank_survivors δ (ε/2) dp du ep2
  obtain ⟨Hc,Hpos,hinge⟩ := capped_actual_adaptive_unsaturated_order
  let D := max Sig (Full+1)
  have Dp : 0<D := sg.trans_le (le_max_left _ _)
  let σ := δ/4
  have sp : 0<σ := by dsimp [σ]; positivity
  let e := δ/(2*(Full+1))
  have en : 0<e := by dsimp [e]; positivity
  have eEq : 1/e=2*(Full+1)/δ := by dsimp [e]; field_simp [dp.ne',show Full+1≠0 by positivity]
  let Speed := max Speed₀ (max 240 (2*(Full+1)/δ))
  have sp1 : 1≤Speed := s₁.trans (le_max_left _ _)
  refine ⟨Speed,sp1,?_⟩
  filter_upwards [survive,hinge,capped_actual_adaptive_regular_second_maximum_quantitative τ η tp tu ηp,
    capped_actual_adaptive_significant_source_reduction δ Full dp fp.le,
    capped_actual_eventually_rare_exclusion_price D Hc σ (ε/2) Dp Hpos sp ep2,
    capped_actual_adaptive_bank_geometry, capped_actual_adaptive_V_budget 1 zero_lt_one,
    capped_actual_adaptive_lower_budgets e en, eventually_ge_atTop (2:ℕ)]
    with M ranks target regular reduce rare geo vol small hm
  intro s A z src ne pr good high low B U κ ell P
  have thresh (L : ℝ) (Ln : 0≤L) (Le : L≤Speed) :
      L^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Ln Le 2) (sq_nonneg _)).trans low
  have lowr := thresh Speed₀ (zero_le_one.trans s₁) (le_max_left _ _)
  have low240 := thresh 240 (by norm_num)
    ((le_max_left _ _).trans (le_max_right _ _))
  have low60 := thresh 60 (by norm_num)
    ((by norm_num : (60:ℝ)≤240).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have lowred := thresh (max 1 (2*(Full+1)/δ)) (zero_le_one.trans (le_max_left _ _))
    (max_le sp1 ((le_max_right _ _).trans (le_max_right _ _)))
  have low1 := thresh 1 zero_le_one sp1
  obtain ⟨E,ES,Em,sec⟩ := regular s A z src ne pr good high low240
  refine ⟨E,ES,Em,sec,?_⟩
  intro T ts data
  obtain ⟨T₀,t0,lost,keep⟩ := ranks s A z src ne pr good high lowr T ts data
  let Bad := T₀.filter (fun b => cappedActualRareBad M U b κ σ z E)
  let V := T₀\Bad
  let X := cappedActualLoad M z
  have Hle := target s A z src ne pr good high (by simpa only [one_pow,one_mul] using low1)
  have Bs : Bad⊆T₀ := filter_subset _ _
  have ell1 : 1≤ell := (by norm_num : (1:ℝ)≤21).trans
    (geo A high (by simpa only [one_pow,one_mul] using low1) (cappedAdaptivePZero M A) le_rfl).2.2.1
  have lx : 0≤log ell := log_nonneg ell1
  have rankPrep (b : ℕ) (b0 : b∈T₀) :
      let S := cappedActualSignificantAtoms M U b κ z
      let O := cappedActualExternalAtoms M U b
      let h := slowActualProfile U b
      (S.card:ℝ)≤D*log ell ∧
        U^4200≤(O\S).prod cappedActualAtomValue ∧
        2+δ/2<cappedActualLoad M z h+S.sum (cappedActualAtomPrice z) ∧ X b≤D*ell := by
    obtain ⟨rk,sr,pow⟩ := keep b b0
    obtain ⟨_,_,un,ol⟩ := data b (t0 b0)
    have red := reduce A high lowred b z (src (ts (t0 b0))) rk un ol
    refine ⟨sr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) lx),pow,red.2.1,?_⟩
    exact red.2.2.trans (by
      have h := mul_le_mul_of_nonneg_right (show Full+1≤D from le_max_right _ _) (zero_le_one.trans ell1)
      nlinarith only [h,ell1])
  have badPrice : Bad.sum X≤(ε/2)*(A.card:ℝ) := by
    apply rare s A Bad E z src ne pr good high low60 (Bs.trans (t0.trans ts))
      ((Em.trans (min_le_right _ _))) (fun b hb => (rankPrep b (Bs hb)).2.2.2) Hle
    intro b hb
    obtain ⟨b0,bd⟩ := mem_filter.mp hb
    obtain ⟨sr,pow,y,xb⟩ := rankPrep b b0
    obtain ⟨_,_,un,_⟩ := data b (t0 b0)
    let K := cappedActualExternalAtoms M U b \ cappedActualSignificantAtoms M U b κ z
    have Kne : K.Nonempty := by
      by_contra hn
      have e := not_nonempty_iff_eq_empty.mp hn
      change U^4200≤K.prod cappedActualAtomValue at pow
      rw [e,prod_empty] at pow
      have hu := (geo A high (by simpa only [one_pow,one_mul] using low1)
        (cappedAdaptivePZero M A) le_rfl).1
      change 2 ≤ U at hu
      have u0 : 0 < U := by omega
      have q : U^1 ≤ U^4200 := Nat.pow_le_pow_right u0 (by decide)
      rw [pow_one] at q
      exact (by decide : ¬ (2:ℕ)≤1) ((hu.trans q).trans pow)
    exact ⟨sr,un,Kne,pow,bd⟩
  have vs : V⊆T₀ := sdiff_subset
  have vts := vs.trans t0
  have q₁ := sum_sdiff (f:=X) t0
  have q₂ := sum_sdiff (f:=X) Bs
  have q₃ := sum_sdiff (f:=X) vts
  change V.sum X+Bad.sum X=T₀.sum X at q₂
  refine ⟨V,vts,by linarith only [q₁,q₂,q₃,lost,badPrice],?_⟩
  intro b bv
  obtain ⟨b0,bn⟩ := mem_sdiff.mp bv
  have notBad : ¬cappedActualRareBad M U b κ σ z E := fun h =>
    bn (mem_filter.mpr ⟨b0,h⟩)
  obtain ⟨sr,pow,y,xb⟩ := rankPrep b b0
  obtain ⟨rk,_,_⟩ := keep b b0
  obtain ⟨_,_,un,ol⟩ := data b (t0 b0)
  have red := reduce A high lowred b z (src (ts (t0 b0))) rk un ol
  refine ⟨notBad,?_,pow,y,?_⟩
  · apply card_le_one.mpr
    intro e he f hf
    by_contra diff
    obtain ⟨es,er⟩ := mem_filter.mp he
    obtain ⟨fs,fr⟩ := mem_filter.mp hf
    exact notBad (Or.inl ⟨e,f,es,fs,diff,er,fr,by dsimp [σ]; linarith only [y]⟩)
  · have err := capped_actual_insignificant_loss M U b κ z
    have kp : 0≤κ := by
      change 0≤1/(ell*cappedAdaptiveF M A)
      have f0 : 0≤cappedAdaptiveF M A := by
        unfold cappedAdaptiveF
        exact le_min (zero_le_one.trans ell1) (sqrt_nonneg _)
      exact div_nonneg zero_le_one (mul_nonneg (zero_le_one.trans ell1) f0)
    have ll := err kp
    have bp := (mem_Ioc.mp (src (ts (t0 b0)))).1
    have hp := slowActualProfile_spec U b bp
    have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
    have lp : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M by omega))
    have vl : cappedAdaptiveV M A≤log (M:ℝ) := (div_le_one lp).mp (vol A high)
    have ul : (U:ℝ)≤exp (log (M:ℝ)) :=
      (Nat.floor_le (exp_pos (cappedAdaptiveV M A)).le).trans (exp_le_exp.mpr vl)
    have um : U≤M := by rw [exp_log mr] at ul; exact_mod_cast ul
    have core := capped_actual_profile_small_load M U b (slowActualProfile U b) z um bp hp.2.1 hp.2.2.2
    have exactCore : (cappedActualSmallAtoms M U b).sum (cappedActualAtomPrice z) =
        cappedActualLoad M z (slowActualProfile U b) := by
      rw [core,capped_actual_profile_eq_smooth U b bp,capped_actual_smooth_profile_load_equal M U b um z]
    rw [exactCore] at ll
    have small' : κ*ell≤e := (small A (by simpa only [eEq] using lowred)).1
    have φ : κ*((cappedActualExternalAtoms M U b).card:ℝ)≤δ/2 := calc
      _ ≤ κ*(Full*ell) := mul_le_mul_of_nonneg_left rk kp
      _ = Full*(κ*ell) := by ring
      _ ≤ Full*e := mul_le_mul_of_nonneg_left small' fp.le
      _ ≤ (Full+1)*e := mul_le_mul_of_nonneg_right (by linarith) en.le
      _ = _ := by dsimp [e]; field_simp [show Full+1≠0 by positivity]; ring
    linarith only [ll,φ]

end
end Erdos708
