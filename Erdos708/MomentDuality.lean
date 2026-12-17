import Erdos708.Minimax

namespace Erdos708
open Finset
noncomputable section
variable {R D : Type*} [Fintype R] [Fintype D]

/-- Rows index labelled masks. For a feasible monomial the corresponding
column is its inclusion indicator on its own profile and zero elsewhere. -/
def maskEval (M : R → D → ℝ) (x : D → ℝ) (r : R) := ∑ j, x j * M r j

def maskMoment (M : R → D → ℝ) (μ : R → ℝ) (j : D) := ∑ r, μ r * M r j

def momentPenalty (M : R → D → ℝ) (c : D → ℝ) (μ ν : R → ℝ) :=
  ∑ j, c j * |maskMoment M ν j - maskMoment M μ j|

theorem mask_moment_pairing (M : R → D → ℝ) (x : D → ℝ) (ν : R → ℝ) :
    ∑ r, ν r * maskEval M x r = ∑ j, x j * maskMoment M ν j := by
  simp only [maskEval,maskMoment,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun r _ => mul_left_comm _ _ _

private def lag (M : R → D → ℝ) (μ U : R → ℝ) (x : D → ℝ) (ν : R → ℝ) :=
  (∑ r, ν r * (maskEval M x r - U r)) - ∑ r, μ r * maskEval M x r

private theorem lag_eq (M : R → D → ℝ) (μ U : R → ℝ) (x : D → ℝ) (ν : R → ℝ) :
    lag M μ U x ν =
      (∑ j, x j * (maskMoment M ν j - maskMoment M μ j)) - ∑ r, ν r * U r := by
  unfold lag
  simp only [mul_sub,sum_sub_distrib,mask_moment_pairing]
  ring

/-- Exact pointwise minorant LP, in terms of all attainable lower bounds K.
The competing measures have arbitrary mass, including the zero measure. -/
theorem minorant_moment_duality (M : R → D → ℝ) (c : D → ℝ) (hc : 0 ≤ c)
    (μ U : R → ℝ) (K : ℝ) :
    (∃ x ∈ Set.Icc (-c) c, maskEval M x ≤ U ∧ K ≤ ∑ r, μ r * maskEval M x r) ↔
    ∀ ν : R → ℝ, 0 ≤ ν → K ≤ (∑ r, ν r * U r) + momentPenalty M c μ ν := by
  classical
  let X := Set.Icc (-c) c
  let g := lag M μ U
  have low (x : D → ℝ) (hx : x ∈ X) (ν : R → ℝ) :
      -(∑ r, ν r * U r) - momentPenalty M c μ ν ≤ g x ν := by
    dsimp only [g,momentPenalty]
    rw [lag_eq]
    have h : -(∑ j, c j * |maskMoment M ν j - maskMoment M μ j|) ≤
        ∑ j, x j * (maskMoment M ν j - maskMoment M μ j) := by
      rw [← sum_neg_distrib]
      refine sum_le_sum fun j _ => ?_
      have jx : |x j| ≤ c j := abs_le.mpr ⟨hx.1 j,hx.2 j⟩
      apply (abs_le.mp _).1
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right jx (abs_nonneg _)
    linarith only [h]
  constructor
  · rintro ⟨x,hx,valid,value⟩ ν hn
    have h := low x hx ν
    have neg : (∑ r, ν r * (maskEval M x r - U r)) ≤ 0 :=
      sum_nonpos fun r _ => mul_nonpos_of_nonneg_of_nonpos (hn r) (sub_nonpos.mpr (valid r))
    dsimp only [g,lag] at h
    linarith only [h,neg,value]
  intro dual
  have ng : X.Nonempty := ⟨0,neg_nonpos.mpr hc,hc⟩
  have cont (ν : R → ℝ) : Continuous (fun x => g x ν) := by
    simp only [g,lag_eq]
    exact (continuous_finset_sum _ fun j _ => (continuous_apply j).mul continuous_const).sub
      continuous_const
  have ax (x z : D → ℝ) (ν : R → ℝ) (a b : ℝ) (ab : a+b = 1) :
      g (a • x + b • z) ν = a*g x ν + b*g z ν := by
    simp only [g,lag_eq,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
      mul_assoc,← mul_sum]
    linear_combination (∑ r, ν r * U r)*ab
  have ay (x : D → ℝ) (ν σ : R → ℝ) (a b : ℝ) (ab : a+b = 1) :
      g x (a • ν + b • σ) = a*g x ν + b*g x σ := by
    simp only [g,lag,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,
      mul_assoc,← mul_sum]
    linear_combination (∑ r, μ r * maskEval M x r)*ab
  have best (ν : R → ℝ) (hn : 0 ≤ ν) : ∃ x ∈ X, g x ν ≤ -K := by
    let d := fun j => maskMoment M ν j - maskMoment M μ j
    let x := fun j => if 0 ≤ d j then -c j else c j
    have bx (j : D) : -c j ≤ x j ∧ x j ≤ c j := by
      have cj : 0 ≤ c j := hc j
      dsimp [x]
      split <;> constructor <;> linarith
    refine ⟨x,⟨fun j => (bx j).1,fun j => (bx j).2⟩,?_⟩
    have exactCost : (∑ j, x j * d j) = -momentPenalty M c μ ν := by
      unfold momentPenalty
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro j _
      change x j * d j = -(c j * |d j|)
      dsimp [x]
      split
      · next h => rw [abs_of_nonneg h,neg_mul]
      · next h => rw [abs_of_neg (lt_of_not_ge h),mul_neg,neg_neg]
    dsimp only [g]
    rw [lag_eq,exactCost]
    linarith only [dual ν hn]
  obtain ⟨x,hx,all⟩ := affine_minimax ng (convex_Icc _ _) isCompact_Icc
    (convex_Ici 0) g cont ax ay (-K) best
  have base := all 0 (Set.mem_Ici.mpr le_rfl)
  simp only [g,lag,Pi.zero_apply,zero_mul,sum_const_zero,zero_sub,neg_le_neg_iff] at base
  refine ⟨x,hx,?_,base⟩
  intro i
  by_contra h
  have pos := sub_pos.mpr (lt_of_not_ge h)
  let t := ((∑ r, μ r * maskEval M x r) - K + 1)/(maskEval M x i-U i)
  have tn : 0 ≤ t := div_nonneg (by linarith) pos.le
  have ne : (Pi.single i t : R → ℝ) ∈ Set.Ici 0 := by
    intro j
    simp only [Pi.zero_apply,Pi.single_apply]
    split <;> first | exact le_rfl | exact tn
  have violation := all _ ne
  simp only [g,lag,Pi.single_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true] at violation
  dsimp [t] at violation
  rw [div_mul_cancel₀ _ pos.ne'] at violation
  linarith

end
end Erdos708
