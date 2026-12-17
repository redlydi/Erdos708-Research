import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Erdos708.Threshold
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

namespace Erdos708
open Finset
variable {ι : Type*} [DecidableEq ι]
noncomputable section

/-- Boolean polynomial evaluated on a mask. On a feasible B all its submasks
are feasible, so this includes precisely the coefficients used in (6). -/
def booleanValue (c : Finset ι → ℝ) (B : Finset ι) := ∑ D ∈ B.powerset, c D

def deletionAverage (x : ι → ℝ) (f : Finset ι → ℝ) (B : Finset ι) :=
  (1 - B.sum x) * f B + ∑ i ∈ B, x i * f (B.erase i)

/-- Joint-threshold report, equation (6), by coefficient comparison. -/
theorem deletion_identity (B : Finset ι) (c : Finset ι → ℝ) (x : ι → ℝ) :
    deletionAverage x (booleanValue c) B =
      ∑ D ∈ B.powerset, (1 - D.sum x) * c D := by
  classical
  have eraseTerms (i : ι) : (B.erase i).powerset = B.powerset.filter (fun D => i ∉ D) := by
    ext D
    simp only [mem_powerset, mem_filter]
    constructor
    · intro sub
      exact ⟨sub.trans (erase_subset _ _),fun h => (not_mem_erase _ _) (sub h)⟩
    · rintro ⟨sub,ni⟩ j hj
      exact mem_erase.mpr ⟨fun eq => ni (eq ▸ hj),sub hj⟩
  have weight (D : Finset ι) (hd : D ∈ B.powerset) :
      ∑ i ∈ B, (if i ∉ D then x i else 0) = B.sum x - D.sum x := by
    rw [← sum_filter]
    have eq : B.filter (fun i => i ∉ D) = B \ D := by ext; simp
    rw [eq, eq_sub_iff_add_eq, sum_sdiff (mem_powerset.mp hd)]
  unfold deletionAverage booleanValue
  simp only [eraseTerms, sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := B), ← sum_add_distrib]
  apply sum_congr rfl
  intro D hd
  have factor (i : ι) : (if i ∉ D then x i * c D else 0) =
      (if i ∉ D then x i else 0) * c D := by split <;> simp_all
  simp_rw [factor]
  rw [← sum_mul, weight D hd, ← add_mul]
  congr 1
  linarith

/-- On an overloaded feasible row the reserve is exactly 1 minus the
cost-weighted sum of prices, the finite identity preceding (6a). -/
theorem deletion_reserve (B : Finset ι) (w x : ι → ℝ) (d : ℝ)
    (prices : ∀ i ∈ B, w i ≤ 1) (over : d+1 ≤ B.sum w) :
    deletionAverage x (fun S => max (S.sum w-d) 0) B - max (B.sum w-d-1) 0 =
      1 - ∑ i ∈ B, x i*w i := by
  have erased (i : ι) (hi : i ∈ B) :
      max ((B.erase i).sum w-d) 0 = (B.sum w-d)-w i := by
    have := sum_erase_add B w hi
    have := prices i hi
    rw [max_eq_left (by linarith)]
    linarith
  unfold deletionAverage
  dsimp only
  rw [max_eq_left (by linarith : 0 ≤ B.sum w-d),
      max_eq_left (by linarith : 0 ≤ B.sum w-d-1)]
  have sumEq := sum_congr (s₁ := B) rfl (fun i hi => congrArg (x i * ·) (erased i hi))
  rw [sumEq]
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, sub_mul, one_mul]
  linarith
/-- On every feasible mask the one-deletion average dominates the source
hinge, including unsaturated rows with zero source excess. -/
theorem deletion_dominates (B : Finset ι) (w x : ι → ℝ) (d : ℝ)
    (prices : ∀ i ∈ B, w i ≤ 1) (costs : ∀ i ∈ B, 0 ≤ x i) (budget : B.sum x ≤ 1) :
    max (B.sum w-d-1) 0 ≤ deletionAverage x (fun S => max (S.sum w-d) 0) B := by
  by_cases over : d+1 ≤ B.sum w
  · have eq := deletion_reserve B w x d prices over
    have le : (∑ i ∈ B, x i * w i) ≤ B.sum x := sum_le_sum fun i hi =>
      by simpa using mul_le_mul_of_nonneg_left (prices i hi) (costs i hi)
    linarith
  · rw [max_eq_right (by linarith : B.sum w-d-1 ≤ 0)]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr budget) (le_max_right _ _))
      (sum_nonneg fun i hi => mul_nonneg (costs i hi) (le_max_right _ _))

end
end Erdos708
