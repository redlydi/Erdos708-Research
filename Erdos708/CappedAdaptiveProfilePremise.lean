import Erdos708.CappedAdaptiveFixedProfileCombine
import Erdos708.CappedAdaptiveUpperDriver

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- The actual expanded-unsaturated marker transfer, without any relative
comparison assumption, at the same parameters as the fixed profile. -/
def CappedActualUnsaturatedTransfer (β τ : ℝ) : Prop :=
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (60:ℝ)^2*(log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      let κ := cappedAdaptiveKappa M A
      ∀ (s h : ℕ) (G : Finset ℕ) (z : ℕ→ℝ) (E : Finset ℕ),
      let P := (primesTo M).filter (fun p : ℕ => U<p ∧ κ<z p)
      let T := exp (log ((M:ℝ)/h)/3)
      let c := cappedActualLoad U z h
      let I := (window s M).filter (fun b => cappedAdaptiveSmoothPart U b=h)
      let Sg b := cappedActualSignificantAtoms M U b κ z
      let B b := cappedAssemblyLargeRareAtoms M U b κ T z E
      let Y b := c+(Sg b).sum (cappedActualAtomPrice z)
      let Y₀ b := c+((Sg b)\(B b)).sum (cappedActualAtomPrice z)
      let expanded b := c+cappedAssemblyRarePrice z (cappedAssemblyFirstRare M U b κ T z E)
      U≤M → 0<U → 0<h → c<1 → (M:ℝ)^(1/5:ℝ)≤(M:ℝ)/h →
      (∀ p : ℕ, p.Prime → p∣h → p≤U) →
      (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
      (∀ p∈E, p∈primesTo M ∧ U<p) →
      ((∑ p∈E, 1/(p:ℝ))+1/(U:ℝ)≤
        β/(144*exp (1+log 4/log 2-log (log 2)+2/log 2))) →
      (∀ p r : ℕ, ∀ J : List ℕ, p∈P\E →
        (∀ q∈J, q∈P\E ∧ q≤r) → p*J.prod*r≤M → z p+(J.map z).sum≤1+τ) →
      G⊆window 0 M →
      (∀ a∈G, slowActualProfile U a=h ∧
        ((Sg a).filter (fun u => u.1∈E ∨ u.2≠1)).card≤1 ∧
        B a=∅ ∧ expanded a<1 ∧ 2<Y a) →
      (∑ a∈G,max (Y a-2) 0)≤((1+β)/(1-β))*
        (∑ b∈I.filter (fun b => expanded b<1),max (Y₀ b-1) 0)+τ*(G.card:ℝ)

/-- The three local source transfers imply the fixed-profile premise of
the adaptive upper-strip driver at exactly the retained profile range. -/
theorem capped_actual_profile_premise_of_unsaturated (δ ε τ β : ℝ)
    (dp : 0<δ) (bp : 0<β) (b1 : β<1) (tn : 0≤τ) (t1 : τ≤1)
    (goodBudget : 6*β+τ≤ε) (unsat : CappedActualUnsaturatedTransfer β τ) :
    CappedActualFixedProfilePremise δ ε τ β := by
  classical
  refine ⟨60,by norm_num,?_⟩
  filter_upwards [capped_actual_fixed_profile_from_unsaturated δ β τ dp bp b1 tn t1,
    unsat,capped_actual_adaptive_bank_geometry,capped_actual_adaptive_V_budget 1 zero_lt_one,
    eventually_ge_atTop (2:ℕ)] with M pay gPay geo vol hm
  intro s A z src ne pr good high low U κ P C E Es marker second h V vs hp stay c1 S Y ready
  have lower : (log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A := by
    have d := sq_nonneg (log (log (log (M:ℝ))))
    nlinarith only [d,low]
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have ml : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M by omega))
  have um : U≤M := by
    have vv := (div_le_one ml).mp (vol A high)
    have uf : (U:ℝ)≤exp (log (M:ℝ)) :=
      (Nat.floor_le (exp_pos (cappedAdaptiveV M A)).le).trans (exp_le_exp.mpr vv)
    rw [exp_log mr] at uf
    exact_mod_cast uf
  have up : 0<U := (by decide : 0<2).trans_le
    (geo A high lower (cappedAdaptivePZero M A) le_rfl).1
  have se : ∀ p∈E, p∈primesTo M ∧ U<p := fun p pp =>
    ⟨(mem_filter.mp (Es pp)).1,(mem_filter.mp (Es pp)).2.1⟩
  by_cases vN : V.Nonempty
  · obtain ⟨a,ha⟩ := vN
    have ap := (mem_Ioc.mp (src (vs ha))).1
    have hEq := (ready a ha).1
    have sm : ∀ p : ℕ, p.Prime → p∣h → p≤U := by
      intro p pp ph
      rw [← hEq] at ph
      have q := (slowActualProfile_spec U a ap).2.2.1 p pp ph
      exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp q).1)
    have paid := pay A high low s h V z E um hp c1 stay sm pr se marker second (vs.trans src) ready
    refine (paid ?_).trans ?_
    · apply gPay A high low s h _ z E um up hp c1 stay sm pr se marker second
      · exact (filter_subset _ _).trans (sdiff_subset.trans (vs.trans src))
      · intro b hb
        obtain ⟨bh,expanded⟩ := mem_filter.mp hb
        obtain ⟨bv,notL⟩ := mem_sdiff.mp bh
        obtain ⟨he,_,r,_,over⟩ := ready b bv
        refine ⟨he,r,not_nonempty_iff_eq_empty.mp (fun non => notL (mem_filter.mpr ⟨bv,non⟩)),
          expanded,?_⟩
        exact (show (2:ℝ)<2+δ/2 by linarith only [dp]).trans over
    · exact add_le_add_left (mul_le_mul_of_nonneg_right goodBudget (Nat.cast_nonneg _)) _
  · rw [not_nonempty_iff_eq_empty.mp vN,sum_empty,card_empty,Nat.cast_zero,mul_zero,add_zero]
    exact sum_nonneg (fun _ _ => le_max_right _ _)

end
end Erdos708
