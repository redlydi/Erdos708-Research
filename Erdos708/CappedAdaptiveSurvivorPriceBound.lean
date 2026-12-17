import Erdos708.CappedAdaptiveRareSurvivors
import Erdos708.CappedActualRootGeometry
import Erdos708.CappedProfileRelativeLoss

namespace Erdos708
open Finset Filter
noncomputable section

/-- §9: a surviving row in any of the three payment classes has bounded
significant excess. This absorbs relative marker loss with no target-price
upper bound. -/
theorem capped_actual_survivor_excess_bound (M U b : ℕ) (κ τ c : ℝ)
    (z : ℕ→ℝ) (E : Finset ℕ) (hb : b∈window 0 M) (tn : 0≤τ) (cu : c<1)
    (price : ∀ p∈primesTo M, z p≤1) :
    let S := cappedActualSignificantAtoms M U b κ z
    let P := (primesTo M).filter (fun p : ℕ => U<p ∧ κ<z p)
    (S.filter (fun u => u.1∈E ∨ u.2≠1)).card≤1 →
    (∀ p r : ℕ, ∀ L : List ℕ, p∈P\E →
      (∀ q∈L, q∈P\E ∧ q≤r) → p*L.prod*r≤M → z p+(L.map z).sum≤1+τ) →
    max (c+S.sum (cappedActualAtomPrice z)-2) 0≤2+τ := by
  classical
  intro S P rare second
  let V := cappedActualExternalAtoms M U b
  let Q := S.filter (fun u => u.1∉E ∧ u.2=1)
  let W := S.filter (fun u => u.1∈E ∨ u.2≠1)
  let R := Q.image Prod.fst
  let v := cappedActualAtomValue
  let w := cappedActualAtomPrice z
  have ST : S⊆V := filter_subset _ _
  have QT : Q⊆V := (filter_subset _ _).trans ST
  have fact (u : ℕ×ℕ) (hu : u∈V) := (mem_cappedActualAtoms M b u).mp (mem_filter.mp hu).1
  have vp (u : ℕ×ℕ) (hu : u∈V) : 0<v u :=
    pow_pos (mem_filter.mp (fact u hu).1).2.pos _
  have inj : Set.InjOn Prod.fst (↑Q : Set (ℕ×ℕ)) := by
    intro x hx y hy xy
    exact Prod.ext xy ((fact x (QT hx)).2.2.symm.trans
      ((congrArg (fun p => b.factorization p) xy).trans (fact y (QT hy)).2.2))
  have pEq : R.prod id=Q.prod v := by
    change (Q.image Prod.fst).prod id=_
    rw [prod_image (fun _ hx _ hy he => inj hx hy he)]
    exact prod_congr rfl fun p ph => by
      change p.1=p.1^p.2
      rw [(mem_filter.mp ph).2.2,pow_one]
  have sEq : R.sum z=Q.sum w := by
    change (Q.image Prod.fst).sum z=_
    rw [sum_image (fun _ hx _ hy he => inj hx hy he)]
    refine sum_congr rfl fun p ph => ?_
    have h1 := (mem_filter.mp ph).2.2
    have pr := price p.1 (fact p (QT ph)).1
    simp [w,cappedActualAtomPrice,h1,min_eq_left pr]
  have data (p : ℕ) (pr : p∈R) : p∈P\E ∧ p.Prime := by
    obtain ⟨u,uq,eq⟩ := mem_image.mp pr
    have h1 := (mem_filter.mp uq).2.2
    have same : u=(p,1) := Prod.ext eq h1
    subst u
    have f := (fact (p,1) (QT uq)).1
    have high := (mem_filter.mp (mem_filter.mp uq).1).2
    change κ < min (z p*(↑(1:ℕ):ℝ)) 1 at high
    rw [Nat.cast_one,mul_one,min_eq_left (price p f)] at high
    exact ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨f,(mem_filter.mp (QT uq)).2,high⟩,
      (mem_filter.mp uq).2.1⟩,(mem_filter.mp f).2⟩
  have fit : R.prod id≤M := by
    rw [pEq]
    calc
      _ ≤ V.prod v := prod_le_prod_of_subset_of_one_le' QT (fun u hu _ => vp u hu)
      _ = b/slowActualProfile U b := capped_actual_external_atom_product M U b hb
      _ ≤ b := Nat.div_le_self _ _
      _ ≤ M := by simpa using (mem_Ioc.mp hb).2
  have bound := capped_regular_list_total_bound R (P\E) M z τ tn
    (fun p h => (data p h).1) (fun p h => (data p h).2.pos) fit
    (fun p h => price p (mem_filter.mp (mem_sdiff.mp h).1).1) second
  rw [sEq] at bound
  have wB : W.sum w≤1 := calc
    _ ≤ ∑ _u∈W,(1:ℝ) := sum_le_sum (fun _ _ => min_le_right _ _)
    _ = W.card := by simp
    _ ≤ _ := by exact_mod_cast rare
  have sB : W.sum w+Q.sum w=S.sum w := by
    have r := sum_filter_add_sum_filter_not S (fun u => u.1∈E ∨ u.2≠1) w
    simpa [W,Q,not_or,not_not] using r
  exact max_le (by linarith only [bound,wB,sB,cu]) (by linarith only [tn])

end
end Erdos708
