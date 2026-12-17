import Erdos708.CappedActualExternalPool
import Erdos708.CappedActualHighRankDyadic

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §7 high full rank, with the original retained-rank and actual
hinge restrictions. All accepted atoms range over the actual universal
source pool, whose reciprocal budget is already checked. -/
theorem capped_actual_adaptive_high_rank_exclusion (δ ε : ℝ) (dp : 0<δ) (du : δ≤1) (ep : 0<ε) :
    ∃ Cut : ℝ, 0<Cut ∧
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p ∈ primesTo M, 0≤z p ∧ z p≤1) →
      0≤objective A (window s M) (cappedActualLoad M z) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let B := cappedAdaptiveB M A
      let U := cappedAdaptiveU M A
      let L := cappedAdaptiveRankConstant
      ∀ T : Finset ℕ, T⊆A →
      (∀ b ∈ T,
        let S := cappedActualExternalAtoms M U b
        let h := slowActualProfile U b
        Cut*log B≤S.card ∧ cappedAdaptiveOmega M b≤L*B ∧
        cappedActualLoad M z h<1 ∧ 2+δ<cappedActualLoad M z b) →
      (∑ b ∈ T, cappedActualLoad M z b)≤ε*(A.card:ℝ) := by
  obtain ⟨Cut,cutp,st⟩ := capped_actual_eventually_high_rank_price δ ε dp du ep
  refine ⟨Cut,cutp,?_⟩
  filter_upwards [st,capped_actual_adaptive_external_pool_mass,
    capped_actual_adaptive_source_exceptions 1 zero_lt_one] with M strip mass budget
  intro s A z src ne pr good high low B U L T TS dat
  let P := cappedSourceExternalPool M U
  have dataP (a : ℕ×ℕ) (ap : a∈P) :
      a.1∈primesTo M ∧ U<a.1 ∧ 0<a.2 := by
    obtain ⟨pm,pu,aj,_⟩ := (capped_source_external_pool_mem M U a).mp ap
    exact ⟨pm,pu,aj⟩
  have source (b : ℕ) (bt : b∈T) := src (TS bt)
  have hb (b : ℕ) (bt : b∈T) : cappedActualLoad M z b≤cappedAdaptiveOmega M b := by
    unfold cappedActualLoad cappedAdaptiveOmega
    apply sum_le_sum
    intro p pm
    exact (min_le_left _ _).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) (pr p pm).2)
  have small : (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b)<1),
          max (cappedActualLoad M z b-1) 0)≤L*(A.card:ℝ)*B :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => le_max_right _ _)).trans
      ((budget s A z src ne pr high).2.2.2 good)
  apply strip A high low s T P z dataP (mass A high) (fun p hp => (pr p hp).1)
    (TS.trans src) _ small
  intro b bt
  obtain ⟨ml,om,h1,load⟩ := dat b bt
  exact ⟨capped_actual_external_atoms_subset_pool M U b (source b bt),ml,
    (capped_actual_external_rank_le_omega M U b).trans om,h1,load,(hb b bt).trans om⟩

end
end Erdos708
