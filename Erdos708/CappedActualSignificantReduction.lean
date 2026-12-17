import Erdos708.CappedActualExternalPool
import Erdos708.CappedActualProfileBridge

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §7 significant rank: after the original high-full-rank exclusion,
discarding the insignificant atoms costs at most half the fixed source
margin, and the full source load is at most (1+Cell). -/
theorem capped_actual_adaptive_significant_source_reduction (δ C : ℝ)
    (dp : 0<δ) (cn : 0≤C) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      let R := max 1 (2*(C+1)/δ)
      R^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      let κ := cappedAdaptiveKappa M A
      let ell := cappedAdaptiveEll M A
      ∀ (b : ℕ) (z : ℕ→ℝ), b∈window 0 M →
      ((cappedActualExternalAtoms M U b).card:ℝ)≤C*ell →
      cappedActualLoad M z (slowActualProfile U b)<1 →
      2+δ<cappedActualLoad M z b →
      let S := cappedActualSignificantAtoms M U b κ z
      S⊆cappedSourceSignificantPool M U κ z ∧
        2+δ/2 < cappedActualLoad M z (slowActualProfile U b)+S.sum (cappedActualAtomPrice z) ∧
        cappedActualLoad M z b ≤ 1+C*ell := by
  let ε := δ/(2*(C+1))
  have ep : 0<ε := div_pos dp (by positivity)
  have eql : 1/ε=2*(C+1)/δ := by dsimp [ε]; field_simp [dp.ne',show C+1≠0 by positivity]
  filter_upwards [eventually_ge_atTop (2:ℕ),capped_actual_adaptive_V_budget 1 zero_lt_one,
    capped_actual_adaptive_lower_budgets ε ep,capped_actual_adaptive_lower_scales (max 1 (1/ε)) (le_max_left _ _)]
    with M hm vcap budget scales
  intro A high R low U κ ell b z hb rank h1 over S
  have lr : (max 1 (1/ε))^2*(log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A := by
    simpa only [eql] using low
  obtain ⟨fR,_,_⟩ := scales A lr
  have f1 : 1≤cappedAdaptiveF M A := (le_max_left _ _).trans fR
  have fpos : 0<cappedAdaptiveF M A := zero_lt_one.trans_le f1
  have ellpos : 0<ell := fpos.trans_le (min_le_left _ _)
  have kp : 0<κ := one_div_pos.mpr (mul_pos ellpos fpos)
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have lp : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M by omega))
  have Vle : cappedAdaptiveV M A≤log (M:ℝ) := (div_le_one lp).mp (vcap A high)
  have um : U≤M := by
    have le : (U:ℝ)≤exp (log (M:ℝ)) :=
      (Nat.floor_le (exp_pos (cappedAdaptiveV M A)).le).trans (exp_le_exp.mpr Vle)
    rw [exp_log mr] at le
    exact_mod_cast le
  have bp := (mem_Ioc.mp hb).1
  obtain ⟨_,divs,_,clean⟩ := slowActualProfile_spec U b bp
  have small : (cappedActualSmallAtoms M U b).sum (cappedActualAtomPrice z) =
      cappedActualLoad M z (slowActualProfile U b) := by
    rw [capped_actual_profile_small_load M U b (slowActualProfile U b) z um bp divs clean,
      capped_actual_profile_eq_smooth U b bp,capped_actual_smooth_profile_load_equal M U b um z]
  have loss := capped_actual_insignificant_loss M U b κ z kp.le
  rw [small] at loss
  have kl : κ*ell≤ε := (budget A lr).1
  have err : κ*((cappedActualExternalAtoms M U b).card:ℝ)≤δ/2 := calc
    _ ≤ κ*(C*ell) := mul_le_mul_of_nonneg_left rank kp.le
    _ = C*(κ*ell) := by ring
    _ ≤ C*ε := mul_le_mul_of_nonneg_left kl cn
    _ ≤ δ/2 := by
      have h := mul_le_mul_of_nonneg_right (show C≤C+1 by linarith) ep.le
      have eq : (C+1)*ε=δ/2 := by dsimp [ε]; field_simp [show C+1≠0 by positivity]; ring
      exact h.trans_eq eq
  have main : 2+δ/2<cappedActualLoad M z (slowActualProfile U b)+S.sum (cappedActualAtomPrice z) :=
    by change cappedActualLoad M z b-(cappedActualLoad M z (slowActualProfile U b)+
      S.sum (cappedActualAtomPrice z)) ≤ _ at loss; linarith only [over,loss,err]
  have all : cappedActualLoad M z b≤1+C*ell := by
    have big : (cappedActualExternalAtoms M U b).sum (cappedActualAtomPrice z) ≤
        ((cappedActualExternalAtoms M U b).card:ℝ) := calc
      _ ≤ ∑ _p ∈ cappedActualExternalAtoms M U b, (1:ℝ) :=
        sum_le_sum (fun p _ => min_le_right _ _)
      _ = _ := by simp
    rw [capped_actual_small_external_load M U b z,small]
    linarith only [h1,big,rank]
  refine ⟨?_,main,all⟩
  intro u hu
  obtain ⟨ue,up⟩ := mem_filter.mp hu
  exact mem_filter.mpr ⟨capped_actual_external_atoms_subset_pool M U b hb ue,up⟩

end
end Erdos708
