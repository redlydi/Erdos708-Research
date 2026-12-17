import Erdos708.CappedActualHighRankStrip
import Erdos708.CappedAdaptiveSignificantMass

namespace Erdos708
open Finset Filter Real
noncomputable section

def cappedSourceExternalPool (M U : ℕ) : Finset (ℕ×ℕ) :=
  (primesTo M\primesTo U).biUnion (fun p => (Icc 1 (Nat.log p M)).image (fun j => (p,j)))

theorem capped_source_external_pool_mem (M U : ℕ) (u : ℕ×ℕ) :
    u∈cappedSourceExternalPool M U ↔ u.1∈primesTo M ∧ U<u.1 ∧ 0<u.2 ∧ u.2≤Nat.log u.1 M := by
  classical
  rcases u with ⟨p,j⟩
  have pm : p∈primesTo M\primesTo U ↔ p∈primesTo M ∧ U<p := by
    constructor
    · intro h
      obtain ⟨hm,hu⟩ := mem_sdiff.mp h
      refine ⟨hm,lt_of_not_ge (fun h => hu (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le h),(mem_filter.mp hm).2⟩))⟩
    · rintro ⟨hm,hu⟩
      exact mem_sdiff.mpr ⟨hm,fun h => (not_lt_of_ge
        (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1))) hu⟩
  unfold cappedSourceExternalPool
  simp only [mem_biUnion,mem_image,Prod.mk.injEq,pm,mem_Icc]
  constructor
  · rintro ⟨q,hq,i,hi,he,rfl⟩
    subst q
    exact ⟨(pm.mp hq).1,(pm.mp hq).2,hi.1,hi.2⟩
  · rintro ⟨hp,hU,hj,hl⟩
    exact ⟨p,pm.mpr ⟨hp,hU⟩,j,⟨hj,hl⟩,rfl,rfl⟩

theorem capped_actual_external_atoms_subset_pool (M U b : ℕ) (hb : b∈window 0 M) :
    cappedActualExternalAtoms M U b⊆cappedSourceExternalPool M U := by
  intro u hu
  obtain ⟨h,wide⟩ := mem_filter.mp hu
  obtain ⟨pM,jp,eq⟩ := (mem_cappedActualAtoms M b u).mp h
  have p := (mem_filter.mp pM).2
  have pos := (mem_Ioc.mp hb).1
  have bM : b≤M := by simpa only [zero_add] using (mem_Ioc.mp hb).2
  have le : u.1^u.2≤M := (Nat.le_of_dvd pos
    ((p.pow_dvd_iff_le_factorization pos.ne').mpr eq.ge)).trans bM
  exact (capped_source_external_pool_mem M U u).mpr
    ⟨pM,wide,jp,Nat.le_log_of_pow_le p.one_lt le⟩

theorem capped_source_external_pool_sum (M U : ℕ) (f : ℕ×ℕ→ℝ) :
    ∑ u ∈ cappedSourceExternalPool M U, f u =
      ∑ p ∈ primesTo M\primesTo U, ∑ j ∈ Icc 1 (Nat.log p M), f (p,j) := by
  classical
  rw [cappedSourceExternalPool,sum_biUnion]
  · apply sum_congr rfl
    intro p hp
    rw [sum_image (by
      intro j hj l hl h
      exact congrArg Prod.snd h)]
  · intro p _ q _ pq
    refine disjoint_left.mpr ?_
    intro u up uq
    obtain ⟨i,_,rfl⟩ := mem_image.mp up
    obtain ⟨j,_,h⟩ := mem_image.mp uq
    exact pq (congrArg Prod.fst h).symm

theorem capped_actual_adaptive_external_pool_mass :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (∑ u ∈ cappedSourceExternalPool M (cappedAdaptiveU M A), 1/(cappedActualAtomValue u:ℝ))
        ≤ 15*cappedAdaptiveEll M A := by
  filter_upwards [capped_actual_adaptive_external_mass] with M h
  intro A range
  rw [capped_source_external_pool_sum]
  simpa only [cappedActualAtomValue,Nat.cast_pow] using h A range

theorem capped_actual_external_rank_le_omega (M U b : ℕ) :
    ((cappedActualExternalAtoms M U b).card:ℝ)≤cappedAdaptiveOmega M b := by
  classical
  let S := (primesTo M).filter (fun p => 0<b.factorization p)
  have ss : cappedActualExternalAtoms M U b⊆cappedActualAtoms M b := filter_subset _ _
  have extCount : ((cappedActualExternalAtoms M U b).card:ℝ)≤(S.card:ℝ) := by
    have hc : (cappedActualAtoms M b).card=S.card := by
      unfold cappedActualAtoms
      exact card_image_of_injOn (fun a _ b _ h => congrArg Prod.fst h)
    exact_mod_cast (card_le_card ss).trans_eq hc
  refine extCount.trans ?_
  calc
    _ = ∑ _p ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ p ∈ S, (b.factorization p:ℝ) := by
      apply sum_le_sum
      intro p hp
      exact_mod_cast (show 1≤b.factorization p from (mem_filter.mp hp).2)
    _ ≤ cappedAdaptiveOmega M b :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)

/-- The actual significant label pool, excluding small bases but
retaining all possible full exponents of its larger bases. -/
def cappedSourceSignificantPool (M U : ℕ) (κ : ℝ) (z : ℕ→ℝ) : Finset (ℕ×ℕ) :=
  (cappedSourceExternalPool M U).filter (fun u => κ<cappedActualAtomPrice z u)

theorem capped_source_significant_pool_mass (M U : ℕ) (κ : ℝ) (z : ℕ→ℝ) :
    (∑ u ∈ cappedSourceSignificantPool M U κ z, 1/(cappedActualAtomValue u:ℝ)) =
      cappedSignificantExternalMass M U κ z := by
  classical
  rw [cappedSourceSignificantPool,sum_filter,capped_source_external_pool_sum]
  simp only [cappedSignificantExternalMass,cappedActualAtomValue,Nat.cast_pow]

/-- §5 (11) in the explicit finite label form used by §7's second
moments and factorial bounds. -/
theorem capped_actual_adaptive_significant_pool_mass :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p ∈ primesTo M, 0≤z p ∧ z p≤1) →
      0≤objective A (window s M) (cappedActualLoad M z) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (60:ℝ)^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let ell := cappedAdaptiveEll M A
      (∑ u ∈ cappedSourceSignificantPool M (cappedAdaptiveU M A) (cappedAdaptiveKappa M A) z,
        1/(cappedActualAtomValue u:ℝ)) ≤ log 8+2*log ell+10/log 2+2 := by
  filter_upwards [capped_actual_adaptive_significant_mass] with M h
  intro s A z src ne pr good high low ell
  rw [capped_source_significant_pool_mass]
  exact h s A z src ne pr good high low

end
end Erdos708
