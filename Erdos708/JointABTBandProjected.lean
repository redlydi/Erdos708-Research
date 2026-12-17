import Erdos708.JointABTBandChart
import Erdos708.JointABTPlanarTailGeometry
import Erdos708.JointActualLimits
namespace Erdos708
open MeasureTheory Set ProbabilityTheory
open scoped ENNReal NNReal
noncomputable section

def abtBandProjectedIntensity (S : Set (ℝ × ℝ)) : Measure ℝ :=
  ((jointABTPlanarTail 0).restrict S).map Prod.snd

theorem abt_band_project_product (S : Set (ℝ × ℝ))
    (hf : jointABTPlanarTail 0 S < ⊤) (n : ℕ) :
    (Measure.pi (fun _ : Fin n => (jointABTPlanarTail 0).restrict S)).map
        (fun z : Fin n → ℝ × ℝ => fun i => (z i).2) =
      Measure.pi (fun _ : Fin n => abtBandProjectedIntensity S) := by
  let μ := (jointABTPlanarTail 0).restrict S
  letI : IsFiniteMeasure μ := ⟨by simpa [μ] using hf⟩
  letI : IsFiniteMeasure (abtBandProjectedIntensity S) := by
    change IsFiniteMeasure (μ.map Prod.snd); infer_instance
  symm
  apply Measure.pi_eq
  intro u hu
  rw [Measure.map_apply (measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd)
    (MeasurableSet.pi Set.countable_univ fun i _ => hu i)]
  have he : (fun z : Fin n → ℝ × ℝ => fun i => (z i).2) ⁻¹' (univ.pi u) =
      univ.pi (fun i => Prod.snd ⁻¹' (u i)) := by ext z; simp
  rw [he,Measure.pi_pi]
  congr 1
  funext i
  exact (Measure.map_apply measurable_snd (hu i)).symm

theorem abt_actual_band_chart_full_janossy (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hfin : jointABTPlanarTail 0 S < ⊤)
    (g : ABTChart ℝ → ℝ≥0∞) (hg : Measurable g)
    (sym : ∀ (n : ℕ) (z : Fin n → ℝ) (π : Equiv.Perm (Fin n)), g ⟨n,z ∘ π⟩ = g ⟨n,z⟩) :
    (∫⁻ q, g (abtActualBandChart S q) ∂jointABTPlanarLaw) =
      ∑' n : ℕ, (n.factorial : ℝ≥0∞)⁻¹ *
        ((∫⁻ z : Fin n → ℝ, g ⟨n,z⟩ ∂Measure.pi (fun _ : Fin n => abtBandProjectedIntensity S)) *
          ENNReal.ofReal (Real.exp (-(jointABTPlanarTail 0 S).toReal))) := by
  classical
  let R (n : ℕ) := {q | (abtActualBandChart S q).1 = n}
  let f := g ∘ abtActualBandChart S
  have fm : Measurable f := hg.comp (abt_actual_band_chart_measurable S hS)
  have rm (n : ℕ) : MeasurableSet (R n) :=
    (abt_chart_rank_measurable.comp (abt_actual_band_chart_measurable S hS)) (measurableSet_singleton n)
  have eq (q : JointABTPlanarConfiguration) : f q = ∑' n, (R n).indicator f q := by
    rw [tsum_eq_single (abtActualBandChart S q).1]
    · exact (indicator_of_mem (show q ∈ R (abtActualBandChart S q).1 from rfl) f).symm
    · exact fun b h => indicator_of_not_mem (show q ∉ R b from Ne.symm h) f
  change (∫⁻ q, f q ∂jointABTPlanarLaw) = _
  rw [lintegral_congr eq]
  rw [lintegral_tsum (fun n => (fm.indicator (rm n)).aemeasurable)]
  congr 1
  funext n
  rw [abt_actual_band_chart_janossy S hS hfin g hg sym n]
  have H := lintegral_map (μ := Measure.pi (fun _ : Fin n => (jointABTPlanarTail 0).restrict S))
    (hg.comp (abt_chart_mk_measurable n))
    (measurable_pi_lambda _ fun i : Fin n => (measurable_pi_apply i : Measurable (fun z : Fin n → ℝ × ℝ => z i)).snd)
  rw [abt_band_project_product S hfin n] at H
  exact congrArg (fun x => (n.factorial : ℝ≥0∞)⁻¹ *
    (x * ENNReal.ofReal (Real.exp (-(jointABTPlanarTail 0 S).toReal)))) H.symm

theorem abt_project_y_closed_band (c : ℝ) :
    abtBandProjectedIntensity (Prod.snd ⁻¹' Icc c 1) =
      (jointABTProjectedTail 0).restrict (Icc c 1) := by
  rw [abtBandProjectedIntensity, ← Measure.restrict_map measurable_snd measurableSet_Icc,
    joint_abt_planar_tail_snd]

theorem abt_pi_measure_smul {X : Type*} [MeasurableSpace X] (n : ℕ)
    (μ : Measure X) [IsFiniteMeasure μ] (r : ℝ≥0∞) (hr : r ≠ ⊤) :
    Measure.pi (fun _ : Fin n => r • μ) = r^n • Measure.pi (fun _ : Fin n => μ) := by
  letI : IsFiniteMeasure (r • μ) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top hr.lt_top (measure_lt_top _ _)⟩
  apply Measure.pi_eq
  intro u hu
  rw [Measure.smul_apply,smul_eq_mul,Measure.pi_pi]
  simp [Measure.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]

theorem abt_poisson_singleton_exact (r : NNReal) (n : ℕ) :
    poissonMeasure r {n} =
      (n.factorial : ℝ≥0∞)⁻¹ * ((r : ℝ≥0∞)^n * ENNReal.ofReal (Real.exp (-r.toReal))) := by
  rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change ENNReal.ofReal (Real.exp (-r.toReal) * r.toReal^n / (n.factorial : ℝ)) = _
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_pow r.coe_nonneg, ENNReal.ofReal_natCast,ENNReal.ofReal_coe_nnreal]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem abt_actual_band_chart_poisson_symmetric (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (r : NNReal) (rp : r ≠ 0) (hm : jointABTPlanarTail 0 S = (r : ℝ≥0∞))
    (g : ABTChart ℝ → ℝ≥0∞) (hg : Measurable g)
    (sym : ∀ (n : ℕ) (z : Fin n → ℝ) (π : Equiv.Perm (Fin n)), g ⟨n,z ∘ π⟩ = g ⟨n,z⟩) :
    (∫⁻ q, g (abtActualBandChart S q) ∂jointABTPlanarLaw) =
      ∫⁻ z, g z ∂abtFinitePoissonChart r ((r : ℝ≥0∞)⁻¹ • abtBandProjectedIntensity S) := by
  let ν := abtBandProjectedIntensity S
  let μ := (r : ℝ≥0∞)⁻¹ • ν
  have P : ν univ = (r : ℝ≥0∞) := by
    change (((jointABTPlanarTail 0).restrict S).map Prod.snd) univ = _
    rw [Measure.map_apply measurable_snd MeasurableSet.univ]
    simpa using hm
  letI : IsFiniteMeasure μ := ⟨by
    change ((r : ℝ≥0∞)⁻¹ • ν) univ < ⊤
    rw [Measure.smul_apply,smul_eq_mul,P,ENNReal.inv_mul_cancel (by simpa using rp) (by simp)]
    exact ENNReal.one_lt_top⟩
  have μr : (r : ℝ≥0∞) • μ = ν := by
    dsimp [μ]
    rw [smul_smul,ENNReal.mul_inv_cancel (by simpa using rp) (by simp),one_smul]
  rw [abt_actual_band_chart_full_janossy S hS (by rw [hm]; simp) g hg sym,hm]
  unfold abtFinitePoissonChart
  rw [lintegral_sum_measure]
  congr 1
  funext n
  change _ = ∫⁻ z, g z ∂(poissonMeasure r {n} •
      (Measure.pi (fun _ : Fin n => μ)).map (Sigma.mk n))
  rw [lintegral_smul_measure,lintegral_map hg (abt_chart_mk_measurable n),
    abt_poisson_singleton_exact, ← show (r : ℝ≥0∞) • μ = abtBandProjectedIntensity S from μr,
    abt_pi_measure_smul n μ _ (by simp),lintegral_smul_measure]
  simp only [ENNReal.coe_toReal, smul_eq_mul]
  ac_rfl

def abtYBand (c : ℝ) : Set (ℝ × ℝ) := Prod.snd ⁻¹' Icc c 1

theorem abt_y_band_project_intensity (c : ℝ) (cp : 0 < c) :
    abtBandProjectedIntensity (abtYBand c) = jointActualLocationIntensity c := by
  rw [abtYBand,abt_project_y_closed_band]
  unfold jointABTProjectedTail jointActualLocationIntensity
  have ee : (fun x : ℝ => ENNReal.ofReal (Real.exp (-(0*x))/x)) =
      (fun x : ℝ => ENNReal.ofReal (x⁻¹)) := by ext x; simp [one_div]
  rw [ee,restrict_withDensity measurableSet_Icc _,
    Measure.restrict_restrict measurableSet_Icc,Set.inter_eq_left.mpr
      (show Icc c (1:ℝ) ⊆ Ioi 0 from fun x hx => cp.trans_le hx.1)]

theorem abt_y_band_intensity_mass (c : ℝ) (cp : 0 < c) (cu : c < 1) :
    jointABTPlanarTail 0 (abtYBand c) = ENNReal.ofReal (Real.log (1/c)) := by
  have h := congrArg (fun μ : Measure ℝ => μ univ) (abt_y_band_project_intensity c cp)
  change (((jointABTPlanarTail 0).restrict (abtYBand c)).map Prod.snd) univ =
    jointActualLocationIntensity c univ at h
  rw [Measure.map_apply measurable_snd MeasurableSet.univ,Set.preimage_univ,
    Measure.restrict_apply_univ] at h
  rw [h,jointActualLocationIntensity,withDensity_apply _ MeasurableSet.univ]
  simp only [Measure.restrict_univ]
  have hi : IntegrableOn (fun y : ℝ => y⁻¹) (Icc c 1) :=
    (continuousOn_id.inv₀ (fun y hy => (cp.trans_le hy.1).ne')).integrableOn_Icc
  have hp : 0 ≤ᵐ[volume.restrict (Icc c 1)] (fun y : ℝ => y⁻¹) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun y hy => inv_nonneg.mpr (cp.le.trans hy.1))
  rw [← ofReal_integral_eq_lintegral_ofReal hi hp,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le cu.le,integral_inv_of_pos cp (cp.trans cu)]

theorem abt_actual_y_band_poisson_symmetric (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (g : ABTChart ℝ → ℝ≥0∞) (hg : Measurable g)
    (sym : ∀ (n : ℕ) (z : Fin n → ℝ) (π : Equiv.Perm (Fin n)), g ⟨n,z ∘ π⟩ = g ⟨n,z⟩) :
    let r := Real.toNNReal (Real.log (1/c))
    (∫⁻ q, g (abtActualBandChart (abtYBand c) q) ∂jointABTPlanarLaw) =
      ∫⁻ z, g z ∂abtFinitePoissonChart r ((r : ℝ≥0∞)⁻¹ • jointActualLocationIntensity c) := by
  intro r
  have rp : 0 < Real.log (1/c) := Real.log_pos ((lt_div_iff₀ cp).2 (by simpa using cu))
  rw [← abt_y_band_project_intensity c cp]
  apply abt_actual_band_chart_poisson_symmetric _ (measurable_snd measurableSet_Icc)
  · exact (Real.toNNReal_pos.mpr rp).ne'
  · exact abt_y_band_intensity_mass c cp cu
  · exact hg
  · exact sym

end
end Erdos708
