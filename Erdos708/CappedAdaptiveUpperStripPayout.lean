import Erdos708.CappedAdaptiveRareSurvivors

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- Last bookkeeping step of §9: the kept overloaded source excess
under the significant witness is the only remaining charge after
the full saturated payment and the actual source exclusions. -/
theorem capped_actual_adaptive_dual_from_kept_payment (δ ε : ℝ)
    (dp : 0<δ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let B := cappedAdaptiveB M A
      let U := cappedAdaptiveU M A
      let κ := cappedAdaptiveKappa M A
      let X := cappedActualLoad M z
      let h := cappedAdaptiveSmoothPart U
      let core b := cappedActualLoad U z (h b)
      let Y b := core b +(cappedActualSignificantAtoms M U b κ z).sum (cappedActualAtomPrice z)
      let R := A.filter (fun a => cappedAdaptiveOmega M a≤cappedAdaptiveRankConstant*B ∧
        (h a:ℝ)≤exp ((4/5:ℝ)*log (M:ℝ)))
      let T := R.filter (fun b => core b<1 ∧ 2+δ<X b)
      ∀ V : Finset ℕ, V⊆T →
      (∑ b∈T\V,X b)≤ε*(A.card:ℝ) →
      (∀ b∈V,X b≤Y b+δ/2) →
      (∑ b∈V,max (Y b-2) 0)≤
        (∑ b∈(window s M).filter (fun b => core b<1),max (X b-1) 0)+ε*(A.card:ℝ) →
      objective A (window s M) X≤(2+δ+4*ε)*(A.card:ℝ) := by
  classical
  filter_upwards [capped_actual_adaptive_source_exceptions ε ep,
    capped_actual_saturated_profiles_eventually ε ep] with M exceptions sat
  intro s A z src ne pr high low B U κ X h core Y R T V VT lost sig paid
  let AS := R.filter (fun b => 1≤core b)
  let AU := R.filter (fun b => core b<1)
  let G := AU\T
  let I := window s M
  let BS := I.filter (fun b => 1≤core b)
  let BU := I.filter (fun b => core b<1)
  let g b := max (X b-1) 0
  let n : ℝ := A.card
  have subR : R⊆A := filter_subset _ _
  have subT : T⊆AU := fun b hb => mem_filter.mpr ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.1⟩
  have subV := VT.trans subT
  have ex : (∑ b∈A\R,X b)≤ε*n := (exceptions s A z src ne pr high).1
  have sf : (∑ b∈AS,X b)-(∑ b∈BS,g b)≤2*(AS.card:ℝ)+ε*n := sat s A z src ne pr high low
  have srcPart : (∑ b∈AS,X b)+(∑ b∈AU,X b) = ∑ b∈R,X b := by
    simpa only [AS,AU,not_le] using sum_filter_add_sum_filter_not R (fun b => 1≤core b) X
  have targetPart : (∑ b∈BS,g b)+(∑ b∈BU,g b) = ∑ b∈I,g b := by
    simpa only [BS,BU,not_le] using sum_filter_add_sum_filter_not I (fun b => 1≤core b) g
  have counts : (AS.card:ℝ)+AU.card=R.card := by
    have e := sum_filter_add_sum_filter_not R (fun b => 1≤core b) (fun _ => (1:ℝ))
    simpa only [AS,AU,not_le,sum_const,nsmul_eq_mul,mul_one] using e
  have Gr : (∑ b∈G,X b)≤(2+δ)*(G.card:ℝ) := by
    calc
      _ ≤ ∑ _b∈G, (2+δ) := by
        apply sum_le_sum
        intro b hb
        obtain ⟨bU,bnot⟩ := mem_sdiff.mp hb
        obtain ⟨br,small⟩ := mem_filter.mp bU
        exact le_of_not_gt (fun over => bnot (mem_filter.mpr ⟨br,small,over⟩))
      _ = _ := by simp [mul_comm] <;> ring
  have Vr : (∑ b∈V,X b)≤(2+δ)*(V.card:ℝ)+(∑ b∈V,max (Y b-2) 0) := by
    calc
      _ ≤ ∑ b∈V, (2+δ+max (Y b-2) 0) := by
        apply sum_le_sum
        intro b hb
        have h := le_max_left (Y b-2) 0
        have u : X b≤Y b+δ/2 := sig b hb
        exact u.trans (calc
          Y b+δ/2 = (Y b-2)+(2+δ/2) := by ring
          _ ≤ max (Y b-2) 0+(2+δ) := add_le_add h (by linarith only [dp])
          _ = _ := by ring)
      _ = _ := by simp [sum_add_distrib,mul_comm] <;> ring
  have countGV : (G.card:ℝ)+V.card≤AU.card := by
    have hg : G.card+T.card=AU.card := by unfold G; rw [card_sdiff subT]; have := card_le_card subT; omega
    exact_mod_cast (show G.card+V.card≤AU.card by
      rw [← hg]; exact Nat.add_le_add_left (card_le_card VT) _)
  have au : (∑ b∈AU,X b)-(∑ b∈BU,g b)≤(2+δ)*(AU.card:ℝ)+2*ε*n := by
    have e₁ := sum_sdiff (f:=X) subT
    have e₂ := sum_sdiff (f:=X) VT
    change (∑ b∈G,X b)+(∑ b∈T,X b)=∑ b∈AU,X b at e₁
    have c := mul_le_mul_of_nonneg_left countGV (show 0≤2+δ by positivity)
    linarith only [paid,lost,e₁,e₂,Gr,Vr,c]
  have rc : (R.card:ℝ)≤n := Nat.cast_le.mpr (card_le_card subR)
  have asc : 0≤(AS.card:ℝ) := Nat.cast_nonneg _
  have bound : 2*(AS.card:ℝ)+(2+δ)*(AU.card:ℝ)≤(2+δ)*n := by
    have g := mul_le_mul_of_nonneg_left rc (show 0≤2+δ by positivity)
    calc
      _ ≤ (2+δ)*(AS.card:ℝ)+(2+δ)*(AU.card:ℝ) := by
        apply add_le_add_right
        exact mul_le_mul_of_nonneg_right (by linarith only [dp]) asc
      _ = (2+δ)*(R.card:ℝ) := by rw [← counts]; ring
      _ ≤ _ := g
  have split := sum_sdiff (f:=X) subR
  change (∑ b∈A,X b)-(∑ b∈I,g b)≤(2+δ+4*ε)*n
  nlinarith only [split,srcPart,targetPart,ex,sf,au,bound]

end
end Erdos708
