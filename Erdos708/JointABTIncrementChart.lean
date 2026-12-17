import Erdos708.JointABTConsecutiveRecovery
import Erdos708.JointABTConsecutiveKernel
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Fin.Basic

namespace Erdos708
open MeasureTheory Set Real Finset Matrix
open scoped ENNReal
noncomputable section

/-- The lower unitriangular matrix of cumulative sums. -/
def jointABTPrefixMatrix (n : ℕ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => if j ≤ i then 1 else 0

theorem joint_abt_prefix_matrix_det (n : ℕ) : (jointABTPrefixMatrix n).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp [jointABTPrefixMatrix]
  · intro i j h
    exact if_neg (not_le_of_gt h)

/-- Coordinates are left endpoint followed by all successive increments. -/
def jointABTPrefix (n : ℕ) : (Fin (n+1) → ℝ) → (Fin (n+1) → ℝ) :=
  Matrix.toLin' (jointABTPrefixMatrix n)

theorem joint_abt_prefix_apply (n : ℕ) (u : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    jointABTPrefix n u i = ∑ j ∈ (univ : Finset (Fin (n+1))).filter (fun j => j ≤ i), u j := by
  change (∑ j, (if j ≤ i then (1:ℝ) else 0) * u j) = _
  rw [sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : j ≤ i <;> simp [h]

theorem joint_abt_prefix_zero (n : ℕ) (u : Fin (n+1) → ℝ) :
    jointABTPrefix n u 0 = u 0 := by
  rw [joint_abt_prefix_apply]
  have e : (univ : Finset (Fin (n+1))).filter (fun j => j ≤ 0) = {0} := by
    ext j
    simp [Fin.le_zero_iff]
  rw [e,sum_singleton]

theorem joint_abt_prefix_step (n : ℕ) (u : Fin (n+1) → ℝ) (i : Fin n) :
    jointABTPrefix n u i.succ = jointABTPrefix n u i.castSucc + u i.succ := by
  rw [joint_abt_prefix_apply,joint_abt_prefix_apply]
  have e : (univ : Finset (Fin (n+1))).filter (fun j => j ≤ i.succ) =
      insert i.succ ((univ : Finset (Fin (n+1))).filter (fun j => j ≤ i.castSucc)) := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert]
    constructor
    · intro h
      by_cases hj : j=i.succ
      · exact Or.inl hj
      · refine Or.inr ?_
        change j.val ≤ i.val
        have h1 : j.val ≤ i.val+1 := h
        have h2 : j.val ≠ i.val+1 := fun hh => hj (Fin.ext hh)
        omega
    · rintro (rfl|h)
      · exact le_rfl
      · exact h.trans (Fin.castSucc_lt_succ i).le
  rw [e,sum_insert (by simp [not_le_of_gt (Fin.castSucc_lt_succ i)]),add_comm]

theorem joint_abt_prefix_volume (n : ℕ) :
    MeasurePreserving (jointABTPrefix n) volume volume := by
  constructor
  · exact (Matrix.toLin' (jointABTPrefixMatrix n)).continuous_of_finiteDimensional.measurable
  · unfold jointABTPrefix
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi
      (by rw [joint_abt_prefix_matrix_det]; exact one_ne_zero),
      joint_abt_prefix_matrix_det,inv_one,abs_one,ENNReal.ofReal_one,one_smul]

theorem joint_abt_prefix_strict_mono_iff (n : ℕ) (u : Fin (n+1) → ℝ) :
    StrictMono (jointABTPrefix n u) ↔ ∀ i : Fin n, 0 < u i.succ := by
  rw [Fin.strictMono_iff_lt_succ]
  constructor
  · intro h i
    have H := h i
    rw [joint_abt_prefix_step] at H
    linarith
  · intro h i
    rw [joint_abt_prefix_step]
    linarith [h i]

/-- Passing between a scalar left endpoint and the packaged increment
coordinates is itself a product-measure isomorphism. -/
theorem joint_abt_cons_volume (n : ℕ) :
    MeasurePreserving (fun z : ℝ × (Fin n → ℝ) => Fin.cons z.1 z.2)
      (volume : Measure (ℝ × (Fin n → ℝ))) (volume : Measure (Fin (n+1) → ℝ)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have pm : MeasurePreserving e volume volume := volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
  have E : (fun z : ℝ × (Fin n → ℝ) => Fin.cons z.1 z.2) = e.symm := by
    funext z
    apply e.injective
    rw [MeasurableEquiv.apply_symm_apply]
    let u : Fin (n+1) → ℝ := Fin.cons z.1 z.2
    change (u 0, fun j : Fin n => u ((0 : Fin (n+1)).succAbove j)) = z
    simp [u]
  rw [E]
  exact pm.symm e

def jointABTPositions (n : ℕ) (z : ℝ × (Fin n → ℝ)) : Fin (n+1) → ℝ :=
  jointABTPrefix n (Fin.cons z.1 z.2)

theorem joint_abt_positions_volume (n : ℕ) :
    MeasurePreserving (jointABTPositions n) volume volume :=
  (joint_abt_prefix_volume n).comp (joint_abt_cons_volume n)

theorem joint_abt_positions_formula (n : ℕ) (z : ℝ × (Fin n → ℝ)) (i : Fin (n+1)) :
    jointABTPositions n z i = z.1 +
      ∑ j ∈ (univ : Finset (Fin n)).filter (fun j => j.val < i.val), z.2 j := by
  rw [jointABTPositions,joint_abt_prefix_apply,sum_filter,Fin.sum_univ_succ,sum_filter]
  simp only [Fin.cons_zero,Fin.cons_succ,if_pos (Fin.zero_le i)]
  congr 1

/-- The parameter-one ABT candidate density expressed in the exact
increments chart; rank n+1 increments means n+2 ordered positions. -/
def jointABTIncrementDensity (n : ℕ) (z : ℝ × (Fin (n+1) → ℝ)) : ℝ≥0∞ :=
  if 0 < z.1 ∧ ∀ i, 0 < z.2 i then
    (∏ i : Fin n, ENNReal.ofReal (z.1 +
      ∑ j ∈ (univ : Finset (Fin (n+1))).filter (fun j => j.val < i.val+1), z.2 j)⁻¹) *
    ENNReal.ofReal ((z.1 + ∑ j, z.2 j)^2)⁻¹
  else 0

theorem joint_abt_increment_density_eq (n : ℕ) (z : ℝ × (Fin (n+1) → ℝ)) :
    jointABTIncrementDensity n z = jointABTConsecutiveDensity n (jointABTPositions (n+1) z) := by
  have h : StrictMono (jointABTPositions (n+1) z) ↔ ∀ i, 0 < z.2 i := by
    rw [jointABTPositions,joint_abt_prefix_strict_mono_iff]
    simp
  have hz : jointABTPositions (n+1) z ⟨0,by omega⟩ = z.1 :=
    joint_abt_prefix_zero (n+1) (Fin.cons z.1 z.2)
  have he : jointABTPositions (n+1) z ⟨n+1,by omega⟩ = z.1 + ∑ j, z.2 j := by
    rw [joint_abt_positions_formula]
    congr 1
    have e : (univ : Finset (Fin (n+1))).filter (fun j => j.val < (⟨n+1,by omega⟩ : Fin (n+2)).val) = Finset.univ := by
      ext j; simp [j.isLt]
    rw [e]
  unfold jointABTIncrementDensity jointABTConsecutiveDensity
  rw [hz,he]
  by_cases hp : 0 < z.1 ∧ ∀ i, 0 < z.2 i
  · rw [if_pos hp,if_pos ⟨h.mpr hp.2,hp.1⟩]
    simp_rw [joint_abt_positions_formula]
  · exact (if_neg hp).trans (if_neg (fun H => hp ⟨H.2,h.mp H.1⟩)).symm

/-- Exact pushforward of the candidate measure, not just a determinant
calculation: no extra Jacobian factor occurs in ABT 7.1. -/
theorem joint_abt_increment_density_pushforward (n : ℕ) :
    Measure.map (jointABTPositions (n+1))
      (volume.withDensity (jointABTIncrementDensity n)) =
      volume.withDensity (jointABTConsecutiveDensity n) := by
  let P := jointABTPositions (n+1)
  have pm := joint_abt_positions_volume (n+1)
  have dc := joint_abt_consecutive_density_measurable n
  apply Measure.ext
  intro S hs
  rw [Measure.map_apply pm.measurable hs,withDensity_apply _ (pm.measurable hs),
    withDensity_apply _ hs]
  simp only [joint_abt_increment_density_eq,← lintegral_indicator (pm.measurable hs),
    ← lintegral_indicator hs]
  have E : (fun z => (P ⁻¹' S).indicator (fun z => jointABTConsecutiveDensity n (P z)) z) =
      (fun z => S.indicator (jointABTConsecutiveDensity n) (P z)) := by
    funext z
    by_cases h : P z ∈ S <;> simp [Set.indicator_apply,h]
  rw [E]
  exact pm.lintegral_comp (dc.indicator hs)


theorem joint_abt_prefix_state_fin_product (a : ℝ) (n : ℕ) (u : Fin n → ℝ) :
    (jointABTPrefixState a (List.ofFn u)).2 =
      ∏ j : Fin n, (a + ∑ i ∈ (univ : Finset (Fin n)).filter (fun i => i ≤ j), u i) := by
  induction n with
  | zero => simp [jointABTPrefixState]
  | succ n ih =>
    have ex : List.ofFn u = List.ofFn (fun j : Fin n => u j.castSucc) ++ [u (Fin.last n)] := by
      simpa only [List.concat_eq_append] using List.ofFn_succ' u
    rw [ex]
    have fold (l : List ℝ) (x : ℝ) :
      (jointABTPrefixState a (l++[x])).2 = (jointABTPrefixState a l).2 *
        ((jointABTPrefixState a l).1+x) := by
      simp [jointABTPrefixState,List.foldl_append]
    rw [fold]
    rw [ih,joint_abt_prefix_state_sum,List.sum_ofFn,Fin.prod_univ_castSucc]
    congr 1
    · apply prod_congr rfl
      intro j _
      rw [sum_filter,sum_filter,Fin.sum_univ_castSucc]
      have h : ¬ Fin.last n ≤ j.castSucc := not_le_of_gt (Fin.castSucc_lt_last j)
      simp [h]
    · rw [sum_filter]
      simp only [Fin.le_last,if_true,Fin.sum_univ_castSucc,add_assoc]

/-- On the positive increment chart the computed iterated rate kernel
is exactly the Radon–Nikodym density that pushes to ordered positions. -/
theorem joint_abt_increment_density_kernel (n : ℕ) (a : ℝ) (y : Fin (n+1) → ℝ)
    (ap : 0 < a) (yp : ∀ i, 0 < y i) :
    jointABTIncrementDensity n (a,y) =
      ENNReal.ofReal (∫ w : ℝ in Ioi 0,
        w * jointABTInnerKernel a (List.ofFn (fun j : Fin n => y j.castSucc)) w *
          exp (-y (Fin.last n)*w)) := by
  have yn : ∀ t ∈ List.ofFn (fun j : Fin n => y j.castSucc), 0 ≤ t := by
    intro t ht
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact (yp j.castSucc).le
  rw [joint_abt_consecutive_kernel_integral a _ _ ap yn (yp _).le,
    joint_abt_prefix_state_fin_product,joint_abt_prefix_state_sum,List.sum_ofFn]
  unfold jointABTIncrementDensity
  rw [if_pos ⟨ap,yp⟩]
  dsimp only
  rw [one_div, mul_inv,ENNReal.ofReal_mul]
  · congr 1
    · rw [← Finset.prod_inv_distrib,ENNReal.ofReal_prod_of_nonneg]
      · apply prod_congr rfl
        intro j _
        rw [sum_filter,sum_filter,Fin.sum_univ_castSucc]
        have h : ¬ (Fin.last n).val < j.val+1 := by simp; omega
        simp only [h,if_false,add_zero]
        congr 3
        apply sum_congr rfl
        intro i _
        have hh : i ≤ j ↔ i.castSucc.val < j.val+1 := by
          change i.val ≤ j.val ↔ i.val < j.val+1; omega
        simp [hh]
      · intro j hj
        exact inv_nonneg.mpr (le_of_lt (add_pos_of_pos_of_nonneg ap
          (sum_nonneg fun i _ => (yp i.castSucc).le)))
    · rw [Fin.sum_univ_castSucc,add_assoc]
  · exact inv_nonneg.mpr (prod_nonneg fun j _ =>
       (add_pos_of_pos_of_nonneg ap (sum_nonneg fun i _ => (yp i.castSucc).le)).le)

end
end Erdos708
