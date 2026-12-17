import Erdos708.JointCanonicalFactorialInterpolation
import Erdos708.JointFiniteSharedMarking

namespace Erdos708
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
noncomputable section

/-- Summation over tuples with distinct labels is summation over
embeddings, preserving the original tuple order. -/
theorem joint_abt_sum_injective_tuple {A : Type*} [Fintype A] (j : ℕ)
    (f : (Fin j → A) → ℝ) :
    (∑ q : Fin j ↪ A, f q) =
      ∑ q : Fin j → A, if Function.Injective q then f q else 0 := by
  classical
  let e : (Fin j ↪ A) ≃ {q : Fin j → A // Function.Injective q} :=
    { toFun := fun q => ⟨q,q.injective⟩
      invFun := fun q => ⟨q.val,q.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← sum_filter Function.Injective f]
  exact (Fintype.sum_equiv e (fun q => f q) (fun q => f q.val) (by intro q; rfl)).trans
    (Finset.sum_subtype _ (fun x => by simp) f).symm

/-- Conditional canonical hinge of a finite chart is exactly the
normalized factorial sum for its selected independent marks. The larger
chart can share those same marks with a different gap selection. -/
theorem joint_abt_canonical_chart_average {c : ℝ} (cu : c≤1) (m : ℕ)
    (κ : Kernel (Set.Icc c 1) (Set.Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (loc : Fin m → Set.Icc c 1) (P : Finset ℕ) (sel : P ↪ Fin m)
    (K : ℕ) (bd : P.card≤K) (d : ℝ) :
    (∫ a : Fin m → Set.Icc (0:ℝ) 1, max
      ((∑ p : P, (a (sel p) : ℝ))-d-1) 0 ∂Measure.pi (fun i => κ (loc i))) =
      ∑ j ∈ range (K+1),
        (∑ q : Fin j ↪ P,
          ∫ w : Fin j → Set.Icc (0:ℝ) 1,
            jointActualDeltaPrice c j d (fun i => (loc (sel (q i)),w i))
              ∂Measure.pi (fun i => κ (loc (sel (q i))))) / (j.factorial:ℝ) := by
  classical
  let μ := Measure.pi (fun i => κ (loc i))
  let Z (a : Fin m → Set.Icc (0:ℝ) 1) (p : ℕ) : JointActualRectangle c :=
    if h : p∈P then (loc (sel ⟨p,h⟩), a (sel ⟨p,h⟩))
    else (⟨c,le_rfl,cu⟩, ⟨0,le_rfl,zero_le_one⟩)
  have read (a : Fin m → Set.Icc (0:ℝ) 1) (p : P) :
      Z a p.val = (loc (sel p), a (sel p)) := dif_pos p.property
  let F (j : ℕ) (q : Fin j ↪ P) (a : Fin m → Set.Icc (0:ℝ) 1) :=
    jointActualDeltaPrice c j d (fun i => (loc (sel (q i)),a (sel (q i))))
  have Fi (j : ℕ) (q : Fin j ↪ P) : Integrable (F j q) μ :=
    ((jointActualDeltaPrice c j d).continuous.comp
      (continuous_pi (fun i => continuous_const.prodMk (continuous_apply (sel (q i)))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have point (a : Fin m → Set.Icc (0:ℝ) 1) :
      max ((∑ p : P, (a (sel p) : ℝ))-d-1) 0 =
        ∑ j ∈ range (K+1), (∑ q : Fin j ↪ P, F j q a)/(j.factorial:ℝ) := by
    have H := joint_canonical_factorial_interpolation c P (Z a) d K bd
    have sumread : (∑ p ∈ P, ((Z a p).2 : ℝ)) = ∑ p : P, (a (sel p) : ℝ) := by
      rw [← sum_attach P (fun p => ((Z a p).2 : ℝ))]
      simp only [attach_eq_univ,read]
    rw [← sumread,← H]
    apply sum_congr rfl
    intro j _
    congr 1
    let D (q : Fin j → P) := jointActualDeltaPrice c j d (fun i => Z a (q i).val)
    calc
      _ = ∑ q : Fin j ↪ P, D q := by
        refine Eq.trans ?_ (joint_abt_sum_injective_tuple j D).symm
        apply sum_congr rfl
        intro q _
        by_cases h : Function.Injective q <;> simp only [h, if_true, if_false, D]
      _ = _ := by
        apply sum_congr rfl
        intro q _
        simp only [D,F,read]
  change (∫ a, max ((∑ p : P, (a (sel p) : ℝ))-d-1) 0 ∂μ) = _
  simp_rw [point]
  rw [integral_finset_sum _ (fun j _ => (integrable_finset_sum _ (fun q _ => Fi j q)).div_const _)]
  apply sum_congr rfl
  intro j _
  rw [integral_div,integral_finset_sum _ (fun q _ => Fi j q)]
  congr 1
  apply sum_congr rfl
  intro q _
  let sub (a : Fin m → Set.Icc (0:ℝ) 1) (i : Fin j) := a (sel (q i))
  let g (w : Fin j → Set.Icc (0:ℝ) 1) :=
    jointActualDeltaPrice c j d (fun i => (loc (sel (q i)),w i))
  have subm : Measurable sub := measurable_pi_lambda _ (fun i => measurable_pi_apply (sel (q i)))
  have gm : Measurable g := (jointActualDeltaPrice c j d).continuous.measurable.comp
    (measurable_pi_lambda _ (fun i => measurable_const.prodMk (measurable_pi_apply i)))
  have h := joint_finite_mark_injective_marginal (fun i => κ (loc i))
    (fun i => sel (q i)) (sel.injective.comp q.injective)
  change (∫ a, g (sub a) ∂μ) = ∫ w, g w ∂Measure.pi (fun i => κ (loc (sel (q i))))
  rw [← integral_map subm.aemeasurable gm.aestronglyMeasurable]
  exact congrArg (fun σ => ∫ w, g w ∂σ) h

end
end Erdos708
