import Erdos708.CappedActualRootGeometry

namespace Erdos708
open Finset
noncomputable section

/-- §7: the actual short/long per-row estimates imply the family
second moment, without applying a relative sieve to short pairs. -/
theorem capped_actual_aggregate_second_moment
    (F : Finset (Finset (ℕ×ℕ))) (s M h U : ℕ) (c K : ℝ)
    (cn : 0≤c) (hp : 0<h)
    (positive : ∀ D ∈ F, 0<D.prod cappedActualAtomValue) :
    let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let H := (M:ℝ)/h*V
    let banks := fun D : Finset (ℕ×ℕ) =>
      cappedActualExactBank s M (h*D.prod cappedActualAtomValue) U
    let S := H*∑ D ∈ F, (1:ℝ)/(D.prod cappedActualAtomValue:ℕ)
    (∀ D∈F, c*(H/(D.prod cappedActualAtomValue:ℕ)) ≤ ((banks D).card:ℝ)) →
    (∀ D∈F, (∑ E∈F, ((banks D∩banks E).card:ℝ)) ≤ K*(H/(D.prod cappedActualAtomValue:ℕ))) →
    (c*S)^2 ≤ ((F.biUnion banks).card:ℝ)*(K*S) := by
  classical
  intro V H banks S lower byrow
  have Vn : 0 ≤ V := by
    apply prod_nonneg
    intro p pp
    have pr := (mem_filter.mp pp).2
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast pr.one_lt.le) (by positivity))
  have Hn : 0≤H := by unfold H; positivity
  have upper : (∑ D ∈ F, ∑ E ∈ F, ((banks D∩banks E).card:ℝ)) ≤ K*S := by
    refine (sum_le_sum byrow).trans_eq ?_
    dsimp [S]
    simp only [div_eq_mul_inv,one_mul,mul_assoc,← mul_sum]
  have low : c*S≤∑ D ∈ F, ((banks D).card:ℝ) := by
    dsimp [S]
    simp only [mul_sum,div_eq_mul_inv,one_mul]
    exact sum_le_sum lower
  have nS : 0≤S := mul_nonneg Hn (sum_nonneg (fun _ _ => by positivity))
  calc
    _ ≤ (∑ D ∈ F, ((banks D).card:ℝ))^2 :=
      pow_le_pow_left₀ (mul_nonneg cn nS) low _
    _ ≤ _ := (family_union_second_moment F banks).trans
      (mul_le_mul_of_nonneg_left upper (by positivity))

end
end Erdos708
