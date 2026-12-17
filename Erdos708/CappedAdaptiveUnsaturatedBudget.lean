import Erdos708.CappedAdaptiveSaturatedProfiles

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- The first conclusion in §7 (15): the saturated banks have paid
their own hinge, so only retained unsaturated source loads and the
discarded full-price error remain in the unsaturated budget. -/
theorem capped_actual_adaptive_unsaturated_budget (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p ∈ primesTo M, 0≤z p ∧ z p≤1) →
      0≤objective A (window s M) (cappedActualLoad M z) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let B := cappedAdaptiveB M A
      let U := cappedAdaptiveU M A
      let R := A.filter (fun a => cappedAdaptiveOmega M a ≤ cappedAdaptiveRankConstant*B ∧
        (cappedAdaptiveSmoothPart U a:ℝ) ≤ exp ((4/5:ℝ)*log (M:ℝ)))
      let AS := R.filter (fun a => 1≤cappedActualLoad U z (cappedAdaptiveSmoothPart U a))
      let AU := R.filter (fun a => cappedActualLoad U z (cappedAdaptiveSmoothPart U a)<1)
      let BU := (window s M).filter (fun b => cappedActualLoad U z (cappedAdaptiveSmoothPart U b)<1)
      (∑ b ∈ BU, max (cappedActualLoad M z b-1) 0) ≤
        2*(AS.card:ℝ) + (∑ a ∈ AU, cappedActualLoad M z a) + ε*(A.card:ℝ) := by
  filter_upwards [capped_actual_saturated_profiles_eventually (ε/2) (half_pos ep),
    capped_actual_adaptive_source_exceptions (ε/2) (half_pos ep)] with M satisfied exceptions
  intro s A z src ne pr good high low B U R AS AU BU
  let I := window s M
  let f a := cappedActualLoad U z (cappedAdaptiveSmoothPart U a)
  let X := cappedActualLoad M z
  let g a := max (X a-1) 0
  let BS := I.filter (fun b => 1≤f b)
  have ex : (∑ b ∈ A\R, X b) ≤ (ε/2)*(A.card:ℝ) := (exceptions s A z src ne pr high).1
  have pay : (∑ a ∈ AS, X a)-(∑ b ∈ BS, g b) ≤ 2*(AS.card:ℝ)+(ε/2)*(A.card:ℝ) :=
    satisfied s A z src ne pr high low
  have split (S : Finset ℕ) (w : ℕ→ℝ) :
      (∑ b ∈ S.filter (fun b => 1≤f b), w b)+
      (∑ b ∈ S.filter (fun b => f b<1), w b) = ∑ b ∈ S, w b := by
    simpa only [not_le] using sum_filter_add_sum_filter_not S (fun b => 1≤f b) w
  have eqA : (∑ a ∈ A, X a) =
      (∑ a ∈ A\R, X a)+(∑ a ∈ AS, X a)+(∑ a ∈ AU, X a) := by
    rw [← sum_sdiff (f:=X) (show R⊆A from filter_subset _ _), ← split R X]
    ring
  have eqI : (∑ b ∈ I, g b)=(∑ b ∈ BS,g b)+(∑ b ∈ BU,g b) := (split I g).symm
  change 0≤(∑ a ∈ A, X a)-(∑ b ∈ I, g b) at good
  rw [eqA,eqI] at good
  change (∑ b ∈ BU, g b) ≤ 2*(AS.card:ℝ)+(∑ a ∈ AU,X a)+ε*(A.card:ℝ)
  linarith only [good,pay,ex]

end
end Erdos708
