import Erdos708.CappedAdaptiveLargeRareProfile
import Erdos708.CappedActualSmallSaturatedProfile
import Erdos708.CappedAdaptiveProfileSumming
import Erdos708.CappedAdaptiveSurvivorPriceBound

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §9: sum the three mutually exclusive source classes using their
actual target resources. The only required transfer is the expanded
unsaturated marker-bank payment. -/
theorem capped_actual_fixed_profile_from_unsaturated (δ ε τ : ℝ)
    (dp : 0<δ) (ep : 0<ε) (e1 : ε<1) (tn : 0≤τ) (t1 : τ≤1) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (60:ℝ)^2*(log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      let κ := cappedAdaptiveKappa M A
      ∀ (s h : ℕ) (V : Finset ℕ) (z : ℕ→ℝ) (E : Finset ℕ),
      let P := (primesTo M).filter (fun p : ℕ => U<p ∧ κ<z p)
      let T := exp (log ((M:ℝ)/h)/3)
      let c := cappedActualLoad U z h
      let I := (window s M).filter (fun b => cappedAdaptiveSmoothPart U b=h)
      let Sg b := cappedActualSignificantAtoms M U b κ z
      let B b := cappedAssemblyLargeRareAtoms M U b κ T z E
      let Y b := c+(Sg b).sum (cappedActualAtomPrice z)
      let Y₀ b := c+((Sg b)\(B b)).sum (cappedActualAtomPrice z)
      let expanded b := c+cappedAssemblyRarePrice z (cappedAssemblyFirstRare M U b κ T z E)
      let L := V.filter (fun a => (B a).Nonempty)
      let G := (V\L).filter (fun a => expanded a<1)
      U≤M → 0<h → c<1 → (M:ℝ)^(1/5:ℝ)≤(M:ℝ)/h →
      (∀ p : ℕ, p.Prime → p∣h → p≤U) →
      (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
      (∀ p∈E, p∈primesTo M ∧ U<p) →
      ((∑ p∈E, 1/(p:ℝ))+1/(U:ℝ)≤
        ε/(144*exp (1+log 4/log 2-log (log 2)+2/log 2))) →
      (∀ p r : ℕ, ∀ J : List ℕ, p∈P\E →
        (∀ q∈J, q∈P\E ∧ q≤r) → p*J.prod*r≤M → z p+(J.map z).sum≤1+τ) →
      V⊆window 0 M →
      (∀ a∈V, slowActualProfile U a=h ∧
        ¬cappedActualRareBad M U a κ (δ/4) z E ∧
        ((Sg a).filter (fun u => u.1∈E ∨ u.2≠1)).card≤1 ∧
        U^4200≤(cappedActualExternalAtoms M U a\Sg a).prod cappedActualAtomValue ∧
        2+δ/2<Y a) →
      (∑ a∈G,max (Y a-2) 0)≤((1+ε)/(1-ε))*
        (∑ b∈I.filter (fun b => expanded b<1),max (Y₀ b-1) 0)+τ*(G.card:ℝ) →
      (∑ a∈V,max (Y a-2) 0)≤
        (∑ b∈I,max (cappedActualLoad M z b-1) 0)+(6*ε+τ)*(V.card:ℝ) := by
  classical
  filter_upwards [capped_actual_adaptive_large_rare_fixed_profile δ ε τ dp ep e1 tn,
    capped_actual_small_saturated_fixed_h ε ep e1.le] with M large saturated
  intro A hi low U κ s h V z E P T c I Sg B Y Y₀ expanded L G um hp c1 stay sm pr ex marker second vw ready unsat
  let F := (V\L).filter (fun a => 1≤expanded a)
  have glo : (log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A := by
    have d := sq_nonneg (log (log (log (M:ℝ))))
    nlinarith only [d,low]
  have fat : ∀ a∈V, max (Y a-2) 0≤3 := by
    intro a ha
    exact (capped_actual_survivor_excess_bound M U a κ τ c z E (vw ha) tn c1
      (fun p pp => (pr p pp).2) (ready a ha).2.2.1 second).trans (by linarith only [t1])
  have total (Q : Finset ℕ) (sub : Q⊆V) :
      (∑ a∈Q,max (Y a-2) 0)≤3*(Q.card:ℝ) := by
    calc
      _ ≤ ∑ _a∈Q,(3:ℝ) := sum_le_sum (fun a ha => fat a (sub ha))
      _ = _ := by simp [mul_comm]
  have ls : L⊆V := filter_subset _ _
  have fs : F⊆V := (filter_subset _ _).trans sdiff_subset
  have gs : G⊆V := (filter_subset _ _).trans sdiff_subset
  have sameI : (window s M).filter (fun b => slowActualProfile U b=h) = I := by
    ext b
    change (b∈(window s M).filter (fun b => slowActualProfile U b=h)) ↔
      b∈(window s M).filter (fun b => cappedAdaptiveSmoothPart U b=h)
    simp only [mem_filter]
    constructor <;> rintro ⟨hb,r⟩ <;> refine ⟨hb,?_⟩ <;>
      simpa only [capped_actual_profile_eq_smooth U b ((Nat.zero_le s).trans_lt (mem_Ioc.mp hb).1)] using r
  have sameF : (window s M).filter (fun b => slowActualProfile U b=h ∧ 1≤expanded b) =
      I.filter (fun b => 1≤expanded b) := by
    rw [← sameI,filter_filter]
  have cleq : cappedActualLoad M z h=c := by
    by_cases vN : V.Nonempty
    · obtain ⟨a,ha⟩ := vN
      have hh := (ready a ha).1
      rw [capped_actual_profile_eq_smooth U a (mem_Ioc.mp (vw ha)).1] at hh
      change cappedActualLoad M z h=cappedActualLoad U z h
      rw [← hh]
      exact capped_actual_smooth_profile_load_equal M U a um z
    · unfold c cappedActualLoad
      have sub : primesTo U⊆primesTo M := fun p pp =>
        mem_filter.mpr ⟨mem_range.mpr
          ((mem_range.mp (mem_filter.mp pp).1).trans_le (Nat.add_le_add_right um 1)),
          (mem_filter.mp pp).2⟩
      symm
      apply sum_subset sub
      intro p pp pne
      have pr := (mem_filter.mp pp).2
      have nd : ¬p∣h := by
        intro div
        exact pne (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (sm p pr div)),pr⟩)
      simp [Nat.factorization_eq_zero_of_not_dvd nd]
  have Lpay : (∑ a∈L,max (Y a-2) 0)≤((1+ε)/(1-ε))*
      (∑ b∈I,(max (Y b-1) 0-max (Y₀ b-1) 0))+τ*(L.card:ℝ) := by
    have pay := large A hi glo s h L z E pr second (ls.trans vw) stay
    simp only [cleq] at pay
    specialize pay c1
    rw [sameI] at pay
    apply pay
    intro a ha
    obtain ⟨profile,bad,rare,slack,over⟩ := ready a (ls ha)
    exact ⟨profile,(mem_filter.mp ha).2,bad,rare,slack,over⟩
  have Fpay : ((1-ε)/(1+ε))*(∑ a∈F,max (Y a-2) 0)≤
      (∑ b∈I.filter (fun b => 1≤expanded b),max (Y₀ b-1) 0) := by
    have pay := saturated A hi low s h F κ z E hp c1 stay sm pr ex marker
    change ((∀ a∈F, a∈cappedActualExactBank 0 M h U ∧
      ((Sg a).filter (fun u => u.1∈E ∨ u.2≠1)).card≤1 ∧ B a=∅ ∧ 1≤expanded a) → _) at pay
    rw [sameF] at pay
    apply pay
    intro a ha
    obtain ⟨hV,hnot⟩ := mem_sdiff.mp (mem_filter.mp ha).1
    have bank := capped_saturated_smooth_bank 0 M U a (vw hV)
    rw [← capped_actual_profile_eq_smooth U a (mem_Ioc.mp (vw hV)).1,(ready a hV).1] at bank
    exact ⟨bank,(ready a hV).2.2.1,not_nonempty_iff_eq_empty.mp (fun h => hnot (mem_filter.mpr ⟨hV,h⟩)),
      (mem_filter.mp ha).2⟩
  have Frel : (∑ a∈F,max (Y a-2) 0)≤((1+ε)/(1-ε))*
       (∑ b∈I.filter (fun b => 1≤expanded b),max (Y₀ b-1) 0)+τ*(F.card:ℝ) := by
    have np : 0<1+ε := by linarith only [ep]
    have dp : 0<1-ε := by linarith only [e1]
    have g := mul_le_mul_of_nonneg_left Fpay (div_nonneg np.le dp.le)
    rw [← mul_assoc,show ((1+ε)/(1-ε))*((1-ε)/(1+ε))=1 by field_simp [np.ne',dp.ne'],one_mul] at g
    exact g.trans (le_add_of_nonneg_right (mul_nonneg tn (Nat.cast_nonneg _)))
  refine capped_actual_profile_three_charges V s M U h κ (6*ε+τ) z E um hp sm
    (fun p pp => (pr p pp).1) ?_ ?_ ?_
  · simpa only [show 2*ε*3=6*ε by ring] using
      capped_relative_source_loss _ _ _ 3 ε τ (Nat.cast_nonneg _) (by norm_num)
        ep.le e1 tn (total L ls) Lpay
  · simpa only [show 2*ε*3=6*ε by ring] using
      capped_relative_source_loss _ _ _ 3 ε τ (Nat.cast_nonneg _) (by norm_num)
        ep.le e1 tn (total F fs) Frel
  · simpa only [show 2*ε*3=6*ε by ring] using
      capped_relative_source_loss _ _ _ 3 ε τ (Nat.cast_nonneg _) (by norm_num)
        ep.le e1 tn (total G gs) unsat

end
end Erdos708
