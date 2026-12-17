import Erdos708.JointStickDensityRecursion

namespace Erdos708
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section

/-- Product uniform splitting ratios; Lebesgue on (0,1) already has
total mass one. -/
def jointStickUniform : Measure ℝ := volume.restrict (Set.Ioo 0 1)

instance : IsProbabilityMeasure jointStickUniform := by
  constructor
  simp [jointStickUniform,Real.volume_Ioo]

/-- Pulling the first coordinate out is an exact product-measure
identity, so the first split and the remaining ratios are independent. -/
theorem joint_stick_uniform_fubini (n : ℕ) (g : (Fin (n+1) → ℝ) → ℝ)
    (hg : Integrable g (Measure.pi (fun _ => jointStickUniform))) :
    (∫ u, g u ∂(Measure.pi (fun _ => jointStickUniform))) =
      ∫ v, ∫ w, g (Fin.cons v w) ∂(Measure.pi (fun _ => jointStickUniform))
        ∂jointStickUniform := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (0 : Fin (n+1))
  have em := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => jointStickUniform) (0 : Fin (n+1))).symm
  have int : Integrable (g ∘ E.symm)
      (jointStickUniform.prod (Measure.pi (fun _ : Fin n => jointStickUniform))) :=
    (em.integrable_comp_emb E.symm.measurableEmbedding).mpr hg
  have eq : (∫ y, (g ∘ E.symm) y ∂
      (jointStickUniform.prod (Measure.pi (fun _ : Fin n => jointStickUniform)))) =
      ∫ u, g u ∂(Measure.pi (fun _ => jointStickUniform)) :=
    em.integral_comp E.symm.measurableEmbedding _
  rw [← eq,integral_prod _ int]
  apply integral_congr_ae
  filter_upwards [] with v
  apply integral_congr_ae
  filter_upwards [] with w
  simp only [Function.comp_apply,E,MeasurableEquiv.piFinSuccAbove_symm_apply,
    Fin.insertNthEquiv,Fin.insertNth_zero,Equiv.coe_fn_mk,cast_eq]



/-- Only indices below n enter the n-part factorial test; a finite input
tuple is therefore extended by zero without changing any of those parts. -/
def jointStickExtend {n : ℕ} (u : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k<n then u ⟨k,hk⟩ else 0

theorem joint_stick_extend_cons_zero {n : ℕ} (v : ℝ) (u : Fin n → ℝ) :
    jointStickExtend (Fin.cons v u) 0=v := by
  simp [jointStickExtend]

theorem joint_stick_extend_cons_succ {n : ℕ} (v : ℝ) (u : Fin n → ℝ) (k : ℕ) :
    jointStickExtend (Fin.cons v u) (k+1)=jointStickExtend u k := by
  by_cases hk : k<n
  · have hs : k+1<n+1 := Nat.succ_lt_succ hk
    simp only [jointStickExtend,dif_pos hs,dif_pos hk]
    exact Fin.cons_succ (α := fun _ => ℝ) v u ⟨k,hk⟩
  · have hs : ¬k+1<n+1 := fun h => hk (Nat.lt_of_succ_lt_succ h)
    simp only [jointStickExtend,dif_neg hs,dif_neg hk]

/-- Integrating the finite path recursion over independent uniform splitting
ratios gives the actual first-uniform-piece factorial recursion for any
integrable ordered test. -/
theorem joint_stick_uniform_factorial_recursion
    (n j : ℕ) (t : ℝ) (f : (Fin (j+1) → ℝ) → ℝ)
    (hf : Integrable (fun u : Fin (n+1) → ℝ =>
      ∑ q : Fin (j+1) ↪ Fin (n+1),f (fun k => jointStickPart t (jointStickExtend u) (q k)))
        (Measure.pi (fun _ => jointStickUniform))) :
    (∫ u : Fin (n+1) → ℝ,
      (∑ q : Fin (j+1) ↪ Fin (n+1),f (fun k => jointStickPart t (jointStickExtend u) (q k)))
        ∂(Measure.pi (fun _ => jointStickUniform))) =
    ∫ v, ∫ w : Fin n → ℝ,
      ((∑ q : Fin (j+1) ↪ Fin n, f
          (fun k => jointStickPart (t*(1-v)) (jointStickExtend w) (q k)))+
        ∑ i : Fin (j+1), ∑ q : Fin j ↪ Fin n, f
          (Fin.insertNth (α := fun _ => ℝ) i (t*v)
            (fun k => jointStickPart (t*(1-v)) (jointStickExtend w) (q k))))
          ∂(Measure.pi (fun _ => jointStickUniform)) ∂jointStickUniform := by
  rw [joint_stick_uniform_fubini n _ hf]
  apply integral_congr_ae
  filter_upwards [] with v
  apply integral_congr_ae
  filter_upwards [] with w
  rw [joint_stick_path_factorial_recursion]
  have eq : (fun k => jointStickExtend (Fin.cons v w) (k+1))=jointStickExtend w :=
    funext (joint_stick_extend_cons_succ v w)
  rw [joint_stick_extend_cons_zero,eq]

end
end Erdos708
