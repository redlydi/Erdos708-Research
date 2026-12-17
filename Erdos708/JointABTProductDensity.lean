import Erdos708.JointABTConsecutiveMeckeTest
import Mathlib.MeasureTheory.Measure.WithDensity

namespace Erdos708
open MeasureTheory Set Real Finset
open scoped ENNReal
noncomputable section

theorem joint_abt_finite_lintegral_product_sigma {L : Type*} [MeasurableSpace L]
    (n : ℕ) (μ : Fin n → Measure L) [∀ i, SigmaFinite (μ i)]
    (f : Fin n → L → ENNReal) (fm : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero =>
      have E : (fun x : Fin 0 → L => ∏ i, f i (x i)) = fun _ => 1 := by
        funext x
        simp
      rw [E,lintegral_one]
      simpa using Measure.pi_empty_univ μ
  | succ n ih =>
      let i : Fin (n+1) := 0
      let F (a : L × (Fin n → L)) := f i a.1 * ∏ j, f (i.succAbove j) (a.2 j)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => L) i
      have mp := measurePreserving_piFinSuccAbove μ i
      have fm' : Measurable F := (fm i).comp measurable_fst |>.mul
        (Finset.measurable_prod _ fun j _ =>
          (fm _).comp ((measurable_pi_apply j).comp measurable_snd))
      have expr (x : Fin (n+1) → L) : F (e x) = ∏ j, f j (x j) := by
        dsimp [F, e]
        rw [i.prod_univ_succAbove]
        rfl
      calc
        _ = ∫⁻ x, F (e x) ∂Measure.pi μ := lintegral_congr_ae (ae_of_all _ fun x => (expr x).symm)
        _ = ∫⁻ z, F z ∂((μ i).prod <| Measure.pi fun j => μ (i.succAbove j)) :=
          mp.lintegral_comp fm'
        _ = _ := by
          rw [lintegral_prod _ fm'.aemeasurable, i.prod_univ_succAbove]
          dsimp [F]
          have tail : Measurable (fun y : Fin n → L => ∏ j, f (i.succAbove j) (y j)) :=
            Finset.measurable_prod _ fun j _ => (fm (i.succAbove j)).comp (measurable_pi_apply j)
          simp_rw [lintegral_const_mul _ tail,ih (fun j => μ (i.succAbove j))
            (fun j => f (i.succAbove j)) (fun j => fm _)]
          rw [lintegral_mul_const _ (fm i)]


/-- Coordinatewise positive densities multiply on a finite product. -/
theorem joint_abt_pi_with_density {X : Type*} [MeasurableSpace X] (n : ℕ)
    (μ : Fin n → Measure X) [∀ i, SigmaFinite (μ i)] (f : Fin n → X → ℝ≥0∞)
    (fm : ∀ i, Measurable (f i)) (ft : ∀ i x, f i x ≠ ⊤) :
    Measure.pi (fun i => (μ i).withDensity (f i)) =
      (Measure.pi μ).withDensity (fun z => ∏ i, f i (z i)) := by
  letI (i : Fin n) : SigmaFinite ((μ i).withDensity (f i)) :=
    SigmaFinite.withDensity_of_ne_top' (ft i)
  apply Measure.pi_eq
  intro S hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),Measure.restrict_pi_pi]
  rw [joint_abt_finite_lintegral_product_sigma n (fun i => (μ i).restrict (S i)) f fm]
  simp_rw [withDensity_apply _ (hs _)]

/-- In the planar Mecke integral, split the selected rate coordinates
from the selected positive mark coordinates. -/
theorem joint_abt_planar_intensity_finite_integral (n : ℕ)
    (g : (Fin n → ℝ×ℝ)→ℝ≥0∞) (gm : Measurable g) :
    (∫⁻ z, g z ∂Measure.pi (fun _ : Fin n => jointABTPlanarTail 0)) =
      ∫⁻ w, ∫⁻ y, (∏ i : Fin n, ENNReal.ofReal (exp (-(w i*y i)))) *
        g (fun i => (w i,y i))
          ∂Measure.pi (fun _ : Fin n => volume.restrict (Ioi (0:ℝ)))
          ∂Measure.pi (fun _ : Fin n => volume.restrict (Ioi (0:ℝ))) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let f (z : ℝ×ℝ) := ENNReal.ofReal (exp (-(z.1*z.2)))
  have fm : Measurable f := ENNReal.measurable_ofReal.comp (by fun_prop)
  change (∫⁻ z,g z ∂Measure.pi (fun _ : Fin n => (μ.prod μ).withDensity f))=_
  rw [joint_abt_pi_with_density n (fun _ => μ.prod μ) (fun _ => f) (fun _ => fm)
    (fun _ _ => ENNReal.ofReal_ne_top)]
  have Fm : Measurable (fun z : Fin n → ℝ×ℝ => ∏ i : Fin n, f (z i)) :=
    Finset.measurable_prod _ (fun i _ => fm.comp (measurable_pi_apply i))
  rw [lintegral_withDensity_eq_lintegral_mul (Measure.pi (fun _ : Fin n => μ.prod μ)) Fm gm]
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)
  have ep := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
    (fun _ => μ) (fun _ => μ)).symm
  let h (z : Fin n → ℝ×ℝ) := (∏ i,f (z i))*g z
  have hm : Measurable h := (Finset.measurable_prod _ (fun i _ =>
    fm.comp (measurable_pi_apply i))).mul gm
  change (∫⁻ z,h z ∂Measure.pi (fun _ : Fin n => μ.prod μ))=_
  rw [← ep.lintegral_comp hm]
  change (∫⁻ z, (h ∘ e.symm) z ∂(Measure.pi (fun _ : Fin n => μ)).prod (Measure.pi (fun _ : Fin n => μ))) = _
  rw [lintegral_prod (h ∘ e.symm) (hm.comp e.symm.measurable).aemeasurable]
  rfl

end
end Erdos708
