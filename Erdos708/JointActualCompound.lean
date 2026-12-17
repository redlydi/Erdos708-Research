import Erdos708.JointActualHingeLimit
import Mathlib.MeasureTheory.Integral.Pi

namespace Erdos708
open Finset Filter Real MeasureTheory
open scoped Topology ENNReal
noncomputable section

def jointMarkedPoissonHinge {K : Type*} [MeasurableSpace K]
    (ν : FiniteMeasure K) (w : K → ℝ) (d : ℝ) : ℝ :=
  ∑' j : ℕ, exp (-(ν : Measure K).real Set.univ) / (j.factorial:ℝ) *
    (∫ x : Fin j → K, max ((∑ i, w (x i))-d) 0 ∂ Measure.pi (fun _ => (ν : Measure K)))

def jointMarkedPoissonPart {K : Type*} [MeasurableSpace K]
    (ν : FiniteMeasure K) (w : K → ℝ) (j : ℕ) : Measure ℝ :=
  ENNReal.ofReal (exp (-(ν : Measure K).real Set.univ) / (j.factorial:ℝ)) •
    Measure.map (fun x : Fin j → K => ∑ i, w (x i))
      (Measure.pi (fun _ => (ν : Measure K)))

/-- The compound Poisson load law, written by count layers with the
unnormalized finite product measures. This also handles zero intensity. -/
def jointMarkedPoissonLoad {K : Type*} [MeasurableSpace K]
    (ν : FiniteMeasure K) (w : K → ℝ) : Measure ℝ :=
  Measure.sum (jointMarkedPoissonPart ν w)

private theorem joint_marked_poisson_sum_measurable {K : Type*} [MeasurableSpace K]
    (w : K → ℝ) (wm : Measurable w) (j : ℕ) :
    Measurable (fun x : Fin j → K => ∑ i, w (x i)) :=
  Finset.measurable_sum _ fun i _ => wm.comp (measurable_pi_apply i)

private theorem joint_marked_poisson_part_finite {K : Type*} [MeasurableSpace K]
    (ν : FiniteMeasure K) (w : K → ℝ) (j : ℕ) :
    IsFiniteMeasure (jointMarkedPoissonPart ν w j) := by
  unfold jointMarkedPoissonPart
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem joint_marked_poisson_part_int {K : Type*} [MeasurableSpace K]
    (ν : FiniteMeasure K) (w : K → ℝ) (wm : Measurable w)
    (j : ℕ) (f : ℝ → ℝ) (fm : Measurable f) :
    (∫ y, f y ∂jointMarkedPoissonPart ν w j) =
    exp (-(ν : Measure K).real Set.univ) / (j.factorial:ℝ) *
      (∫ x : Fin j → K, f (∑ i, w (x i)) ∂Measure.pi (fun _ => (ν : Measure K))) := by
  unfold jointMarkedPoissonPart
  rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (joint_marked_poisson_sum_measurable w wm j).aemeasurable
      fm.aestronglyMeasurable]

private theorem joint_marked_poisson_part_exp {K : Type*} [MeasurableSpace K]
    (ν : FiniteMeasure K) (w : K → ℝ) (wm : Measurable w) (j : ℕ) (s : ℝ) :
    (∫ y, exp (s*y) ∂jointMarkedPoissonPart ν w j) =
    exp (-(ν : Measure K).real Set.univ) / (j.factorial:ℝ) *
      (∫ z, exp (s*w z) ∂(ν : Measure K))^j := by
  rw [joint_marked_poisson_part_int ν w wm j _ (by fun_prop)]
  congr 1
  simp_rw [mul_sum,exp_sum]
  letI : MeasureSpace K := { toMeasurableSpace := ‹MeasurableSpace K›, volume := (ν : Measure K) }
  letI : SigmaFinite (volume : Measure K) := by change SigmaFinite (ν : Measure K); infer_instance
  have H := integral_fintype_prod_eq_pow (Fin j) (fun z : K => exp (s*w z))
  simpa only [Fintype.card_fin] using H

private theorem joint_marked_poisson_part_exp_integrable {K : Type*} [MeasurableSpace K]
    (ν : FiniteMeasure K) (w : K → ℝ) (wm : Measurable w)
    (wp : ∀ z, 0 ≤ w z ∧ w z ≤ 1) (j : ℕ) (s : ℝ) :
    Integrable (fun y => exp (s*y)) (jointMarkedPoissonPart ν w j) := by
  letI := joint_marked_poisson_part_finite ν w j
  have ae : ∀ᵐ y ∂jointMarkedPoissonPart ν w j, y ∈ Set.Icc (0:ℝ) j := by
    have H (x : Fin j → K) : (∑ i, w (x i)) ∈ Set.Icc (0:ℝ) j := ⟨
          sum_nonneg (fun i _ => (wp (x i)).1),
          (sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin j))) => (wp (x i)).2)).trans_eq (by simp)⟩
    rw [ae_iff,jointMarkedPoissonPart,Measure.smul_apply]
    change ENNReal.ofReal _ • (Measure.map _ _) (Set.Icc (0:ℝ) (j:ℝ))ᶜ = 0
    rw [Measure.map_apply (joint_marked_poisson_sum_measurable w wm j) measurableSet_Icc.compl]
    have he : (fun x : Fin j → K => ∑ i, w (x i)) ⁻¹' (Set.Icc (0:ℝ) (j:ℝ))ᶜ = ∅ := by
      ext x
      simp [H x]
    rw [he,measure_empty,smul_zero]
  apply (MemLp.of_bound (p := ⊤)
    (show AEStronglyMeasurable (fun y : ℝ => exp (s*y)) (jointMarkedPoissonPart ν w j) from
      (by fun_prop : Continuous (fun y : ℝ => exp (s*y))).aestronglyMeasurable) (exp (|s| * j)) ?_).integrable
      (show (1:ℝ≥0∞) ≤ ⊤ from le_top)
  filter_upwards [ae] with y hy
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self s) hy.1).trans
    (mul_le_mul_of_nonneg_left hy.2 (abs_nonneg s)))

/-- Exact transform of the marked compound Poisson law, with any real
argument, so both the Laplace transform and the exponential moment follow. -/
theorem joint_marked_poisson_exponential {K : Type*} [MeasurableSpace K]
    (ν : FiniteMeasure K) (w : K → ℝ) (wm : Measurable w)
    (wp : ∀ z, 0 ≤ w z ∧ w z ≤ 1) (s : ℝ) :
    Integrable (fun y => exp (s*y)) (jointMarkedPoissonLoad ν w) ∧
    (∫ y, exp (s*y) ∂jointMarkedPoissonLoad ν w) =
      exp ((∫ z, exp (s*w z) ∂(ν : Measure K)) - (ν : Measure K).real Set.univ) := by
  let M := (ν : Measure K).real Set.univ
  let E := ∫ z, exp (s*w z) ∂(ν : Measure K)
  have series : HasSum (fun j : ℕ => exp (-M)/ (j.factorial:ℝ) * E^j) (exp (E-M)) := by
    have h := NormedSpace.expSeries_div_hasSum_exp ℝ E
    rw [← exp_eq_exp_ℝ] at h
    convert h.mul_left (exp (-M)) using 1
    · ext j; ring
    · rw [← exp_add]; congr 1; ring
  have part (j : ℕ) := joint_marked_poisson_part_exp ν w wm j s
  have vp (j : ℕ) := joint_marked_poisson_part_exp_integrable ν w wm wp j s
  have positive : ∀ y : ℝ, 0 ≤ exp (s*y) := fun _ => (exp_pos _).le
  have ep : 0 ≤ E := integral_nonneg (fun z => positive (w z))
  have hs : ∀ j : ℕ, 0 ≤ exp (-M)/(j.factorial:ℝ) * E^j := by intro j; positivity
  have int : Integrable (fun y => exp (s*y)) (jointMarkedPoissonLoad ν w) := by
    constructor
    · exact (by fun_prop : Continuous (fun y : ℝ => exp (s*y))).aestronglyMeasurable
    · rw [hasFiniteIntegral_iff_ofReal (.of_forall positive),jointMarkedPoissonLoad,
        lintegral_sum_measure]
      simp_rw [← ofReal_integral_eq_lintegral_ofReal (vp _) (.of_forall positive),part]
      rw [← ENNReal.ofReal_tsum_of_nonneg hs series.summable,series.tsum_eq]
      exact ENNReal.ofReal_lt_top
  refine ⟨int,?_⟩
  rw [jointMarkedPoissonLoad,integral_sum_measure int]
  simp_rw [part]
  exact series.tsum_eq

theorem joint_marked_poisson_probability {K : Type*} [MeasurableSpace K]
    (ν : FiniteMeasure K) (w : K → ℝ) (wm : Measurable w)
    (wp : ∀ z, 0 ≤ w z ∧ w z ≤ 1) :
    IsProbabilityMeasure (jointMarkedPoissonLoad ν w) := by
  obtain ⟨h,hh⟩ := joint_marked_poisson_exponential ν w wm wp 0
  simp only [zero_mul,exp_zero] at h hh
  letI := (integrable_const_iff_isFiniteMeasure (by norm_num : (1:ℝ) ≠ 0)).mp h
  simp only [integral_const,smul_eq_mul,mul_one,sub_self,exp_zero] at hh
  exact ⟨by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (jointMarkedPoissonLoad ν w) Set.univ)]
    change ENNReal.ofReal ((jointMarkedPoissonLoad ν w).real Set.univ) = 1
    rw [hh,ENNReal.ofReal_one]⟩

theorem joint_marked_poisson_nonnegative {K : Type*} [MeasurableSpace K]
    (ν : FiniteMeasure K) (w : K → ℝ) (wm : Measurable w) (wp : ∀ z, 0 ≤ w z) :
    ∀ᵐ y ∂jointMarkedPoissonLoad ν w, 0 ≤ y := by
  have hm : MeasurableSet {y : ℝ | ¬ 0 ≤ y} :=
    (measurableSet_le (measurable_const (a := (0:ℝ))) measurable_id).compl
  rw [ae_iff,jointMarkedPoissonLoad,Measure.sum_apply _ hm]
  apply ENNReal.tsum_eq_zero.mpr
  intro j
  rw [jointMarkedPoissonPart,Measure.smul_apply,Measure.map_apply
     (joint_marked_poisson_sum_measurable w wm j) hm]
  have h : (fun x : Fin j → K => ∑ i, w (x i)) ⁻¹' {y : ℝ | ¬ 0 ≤ y} = ∅ := by
    ext x
    simp [sum_nonneg fun i (_ : i ∈ (univ : Finset (Fin j))) => wp (x i)]
  rw [h,measure_empty,smul_zero]

theorem joint_marked_poisson_hinge_eq {K : Type*} [MeasurableSpace K]
    (ν : FiniteMeasure K) (w : K → ℝ) (wm : Measurable w)
    (wp : ∀ z, 0 ≤ w z ∧ w z ≤ 1) (d : ℝ) (dp : 0 ≤ d) :
    (∫ y, max (y-d) 0 ∂jointMarkedPoissonLoad ν w) = jointMarkedPoissonHinge ν w d := by
  have ex := (joint_marked_poisson_exponential ν w wm wp 1).1
  simp only [one_mul] at ex
  have hi : Integrable (fun y => max (y-d) 0) (jointMarkedPoissonLoad ν w) := by
    apply ex.mono' (by fun_prop : Continuous (fun y : ℝ => max (y-d) 0)).aestronglyMeasurable
    filter_upwards [joint_marked_poisson_nonnegative ν w wm (fun z => (wp z).1)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact (max_le (sub_le_self _ dp) hy).trans (by linarith [Real.add_one_le_exp y])
  rw [jointMarkedPoissonLoad,integral_sum_measure hi,jointMarkedPoissonHinge]
  congr 1
  funext j
  exact joint_marked_poisson_part_int ν w wm j _ (by fun_prop)


/-- Source §3: the actual full-band independent hinge converges to the
exact marked compound Poisson hinge, including a moving threshold. -/
theorem joint_actual_independent_hinge_limit (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (conv : Tendsto (fun n => jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n))
      atTop (𝓝 ν)) (d : ℕ → ℝ) (d₀ : ℝ) (dp : 0 ≤ d₀)
    (dc : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => ∑ B ∈ (jointActualPrimeBand c 1 (t n)).powerset,
      jointBernoulliMass (jointActualPrimeBand c 1 (t n)) (fun p => 1/(p:ℝ)) B *
        max (B.sum (w n)-d n) 0) atTop
      (𝓝 (jointMarkedPoissonHinge ν (fun z : JointActualRectangle c => (z.2:ℝ)) d₀)) := by
  let v : JointActualRectangle c → ℝ := fun z => (z.2:ℝ)
  let μ := jointMarkedPoissonLoad ν v
  let s : ℕ → ℝ := fun k => -(k:ℝ)
  have vc : Continuous v := continuous_subtype_val.comp continuous_snd
  have vp (z : JointActualRectangle c) : 0 ≤ v z ∧ v z ≤ 1 := z.2.property
  letI : IsProbabilityMeasure μ := joint_marked_poisson_probability ν v vc.measurable vp
  have mz := joint_marked_poisson_nonnegative ν v vc.measurable (fun z => (vp z).1)
  have mi : Integrable Real.exp μ := by
    simpa [μ] using (joint_marked_poisson_exponential ν v vc.measurable vp 1).1
  let A (k : ℕ) := ∫ z, (exp (s k*v z)-1) ∂(ν : Measure (JointActualRectangle c))
  have law (k : ℕ) : (∫ y, exp (s k*y) ∂μ) = exp (A k) := by
    rw [(joint_marked_poisson_exponential ν v vc.measurable vp (s k)).2]
    have cont : Continuous (fun z => exp (s k*v z)) :=
      continuous_exp.comp (continuous_const.mul vc)
    have i : Integrable (fun z => exp (s k*v z)) (ν : Measure (JointActualRectangle c)) :=
      BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact
        (⟨_,cont⟩ : C(JointActualRectangle c, ℝ)))
    dsimp [A]
    rw [integral_sub i (integrable_const _),integral_const,smul_eq_mul,mul_one]
  have ltg (k : ℕ) : Tendsto (fun n => ∑ p ∈ jointActualPrimeBand c 1 (t n),
      (1/(p:ℝ))*(exp (-(k:ℝ)*w n p)-1)) atTop (𝓝 (A k)) := by
    let f : C(JointActualRectangle c, ℝ) :=
      ⟨fun z => exp (s k*v z)-1,
        (continuous_exp.comp (continuous_const.mul vc)).sub continuous_const⟩
    have H := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp conv
      (BoundedContinuousFunction.mkOfCompact f)
    have H' : Tendsto (fun n => ∑ p : jointActualPrimeBand c 1 (t n),
        (1/(p.val:ℝ))*(exp (-(k:ℝ)*w n p.val)-1)) atTop (𝓝 (A k)) := by
      simpa only [BoundedContinuousFunction.mkOfCompact_apply,
        joint_actual_marked_intensity_integral] using H
    exact H'.congr' (.of_forall fun n => Finset.sum_coe_sort
      (s := jointActualPrimeBand c 1 (t n))
      (f := fun p : ℕ => (1/(p:ℝ))*(exp (-(k:ℝ)*w n p)-1)))
  have result := joint_actual_moving_hinge_from_law c cp cu t grow
    (fun n => jointActualPrimeBand c 1 (t n)) (fun _ => Finset.Subset.rfl) w wp
    μ mz mi A ltg law d d₀ dp dc
  rwa [joint_marked_poisson_hinge_eq ν v vc.measurable vp d₀ dp] at result

/-- Zero marking transfers the exact same limit to an arbitrary active
subset of the actual arithmetic prime band. -/
theorem joint_actual_active_independent_hinge_limit (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (P : ℕ → Finset ℕ) (sub : ∀ n, P n ⊆ jointActualPrimeBand c 1 (t n))
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n),
      0 ≤ (if p ∈ P n then w n p else 0) ∧ (if p ∈ P n then w n p else 0) ≤ 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (conv : Tendsto (fun n => jointActualMarkedIntensity c (t n) (tp n)
      (fun p => if p ∈ P n then w n p else 0) (wp n)) atTop (𝓝 ν))
    (d : ℕ → ℝ) (d₀ : ℝ) (dp : 0 ≤ d₀) (dc : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => ∑ B ∈ (P n).powerset,
      jointBernoulliMass (P n) (fun p => 1/(p:ℝ)) B *
        max (B.sum (w n)-d n) 0) atTop
      (𝓝 (jointMarkedPoissonHinge ν (fun z : JointActualRectangle c => (z.2:ℝ)) d₀)) := by
  have result := joint_actual_independent_hinge_limit c cp cu t tp grow
    (fun n p => if p ∈ P n then w n p else 0) wp ν conv d d₀ dp dc
  exact result.congr' (.of_forall (fun n => joint_actual_zero_mark_independent_hinge
    (P n) (jointActualPrimeBand c 1 (t n)) (sub n) (w n) (fun p => 1/(p:ℝ)) (d n)))

end
end Erdos708
