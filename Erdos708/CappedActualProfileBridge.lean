import Erdos708.CappedAdaptiveSaturatedProfiles
import Erdos708.SlowActualReserve

namespace Erdos708
open Finset
noncomputable section

/-- The two imported presentations of the exact small-prime label
agree on every positive integer. -/
theorem capped_actual_profile_eq_smooth (U b : ℕ) (bp : 0<b) :
    slowActualProfile U b = cappedAdaptiveSmoothPart U b := by
  let h := cappedAdaptiveSmoothPart U b
  have bw : b∈window 0 b := mem_Ioc.mpr ⟨bp,by simp⟩
  have hbank := capped_saturated_smooth_bank 0 b U b bw
  obtain ⟨_,divs,_,clean⟩ := mem_filter.mp hbank
  have hp : 0<h := Nat.pos_of_dvd_of_pos divs bp
  have factor (p : ℕ) (pr : p.Prime) (pd : p∣h) : p∈primesTo U := by
    by_contra miss
    have e := capped_saturated_smooth_factorization U b p
    rw [if_neg miss] at e
    have pos := pr.factorization_pos_of_dvd hp.ne' pd
    change 0<h.factorization p at pos
    change h.factorization p=0 at e
    omega
  exact (slow_exact_profile_partition U b bp).unique (slowActualProfile_spec U b bp)
    ⟨hp,divs,factor,clean⟩

/-- A small-prime profile has the same capped load with or without
the exterior prime bases in the index set. -/
theorem capped_actual_smooth_profile_load_equal (M U b : ℕ) (um : U≤M) (z : ℕ→ℝ) :
    cappedActualLoad M z (cappedAdaptiveSmoothPart U b) =
      cappedActualLoad U z (cappedAdaptiveSmoothPart U b) := by
  have sub : primesTo U⊆primesTo M := fun p hp =>
    mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hp).1)
      (Nat.add_le_add_right um 1)),(mem_filter.mp hp).2⟩
  unfold cappedActualLoad
  symm
  apply sum_subset sub
  intro p hp outside
  rw [capped_saturated_smooth_factorization,if_neg outside]
  simp

end
end Erdos708
