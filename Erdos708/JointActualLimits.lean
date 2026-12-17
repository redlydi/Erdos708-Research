import Erdos708.JointActualZeroMarks
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.DenseEmbedding
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Sequences

namespace Erdos708
open Finset Filter Real MeasureTheory Topology
open scoped Topology ENNReal NNReal
noncomputable section

/-!
Source: `reports/05-global/erdos708-stage4-joint-threshold-duality.md`,
Section 3, line 47. The measures below use the full closed prime band.
The compactness argument is implemented by the weak dual of continuous
tests and Riesz representation. The countable dense tests supply the
sequential step needed after weak dual compactness.
-/

/-- The compact rectangle of logarithmic prime locations and prices. -/
abbrev JointActualRectangle (c : ℝ) := Set.Icc c 1 × Set.Icc (0:ℝ) 1

private theorem joint_actual_dual_ball_first_countable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E]
    (C : ℝ) :
    FirstCountableTopology
      {Λ : WeakDual ℝ E | ‖WeakDual.toNormedDual Λ‖ ≤ C} := by
  let S : Set (WeakDual ℝ E) := {Λ | ‖WeakDual.toNormedDual Λ‖ ≤ C}
  have compact : IsCompact S := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (WeakDual.isCompact_closedBall ℝ (0 : NormedSpace.Dual ℝ E) C)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp compact
  let tests := TopologicalSpace.denseSeq E
  let eval : S → ℕ → ℝ := fun Λ k => Λ.val (tests k)
  have continuous_eval : Continuous eval := continuous_pi fun k =>
    (WeakDual.eval_continuous (tests k)).comp continuous_subtype_val
  have injective_eval : Function.Injective eval := by
    intro Λ Γ h
    apply Subtype.ext
    apply DFunLike.ext
    have eq := (TopologicalSpace.denseRange_denseSeq E).equalizer
      (WeakDual.toNormedDual Λ.val).continuous
      (WeakDual.toNormedDual Γ.val).continuous
      (by funext k; exact congr_fun h k)
    exact congr_fun eq
  exact (continuous_eval.isClosedEmbedding injective_eval).isEmbedding.firstCountableTopology

private theorem joint_actual_compact_measure_subsequence
    {K : Type*} [MetricSpace K] [CompactSpace K] [SecondCountableTopology K]
    [MeasurableSpace K] [BorelSpace K]
    (μ : ℕ → FiniteMeasure K) (C : ℝ) (Cp : 0 ≤ C)
    (mass : ∀ n, (μ n : Measure K).real Set.univ ≤ C) :
    ∃ (ν : FiniteMeasure K) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  let F : ℕ → C(K, ℝ) →ₗ[ℝ] ℝ := fun n =>
    { toFun := fun f => ∫ x, f x ∂(μ n : Measure K)
      map_add' := fun f g => integral_add
        (BoundedContinuousFunction.integrable (μ n : Measure K)
          (BoundedContinuousFunction.mkOfCompact f))
        (BoundedContinuousFunction.integrable (μ n : Measure K)
          (BoundedContinuousFunction.mkOfCompact g))
      map_smul' := fun r f => integral_smul r (fun x => f x) }
  have bound (n : ℕ) (f : C(K, ℝ)) : ‖F n f‖ ≤ C*‖f‖ := by
    have h := norm_integral_le_of_norm_le_const
      (μ := (μ n : Measure K))
      (Filter.Eventually.of_forall (fun x => f.norm_coe_le_norm x))
    exact h.trans ((mul_le_mul_of_nonneg_left (mass n) (norm_nonneg f)).trans_eq
      (mul_comm _ _))
  let A : ℕ → WeakDual ℝ C(K, ℝ) := fun n =>
    NormedSpace.Dual.toWeakDual ((F n).mkContinuous C (bound n))
  let S : Set (WeakDual ℝ C(K, ℝ)) :=
    {Λ | ‖WeakDual.toNormedDual Λ‖ ≤ C}
  have compact : IsCompact S := by
    simpa only [Metric.closedBall, dist_zero_right] using
      (WeakDual.isCompact_closedBall ℝ (0 : NormedSpace.Dual ℝ C(K, ℝ)) C)
  letI : CompactSpace S := isCompact_iff_compactSpace.mp compact
  letI : FirstCountableTopology S := joint_actual_dual_ball_first_countable C
  have inside (n : ℕ) : A n ∈ S := (F n).mkContinuous_norm_le Cp (bound n)
  let seq : ℕ → S := fun n => ⟨A n, inside n⟩
  obtain ⟨Λ,φ,mono,conv⟩ := CompactSpace.tendsto_subseq seq
  have evalconv (f : C(K, ℝ)) :
      Tendsto (fun n => F (φ n) f) atTop (𝓝 (Λ.val f)) :=
    ((WeakDual.eval_continuous f).comp continuous_subtype_val).tendsto Λ |>.comp conv
  let L : CompactlySupportedContinuousMap K ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f => Λ.val f.toContinuousMap
      map_add' := fun f g => by
        change Λ.val (f.toContinuousMap+g.toContinuousMap) = _
        exact map_add Λ.val _ _
      map_smul' := fun r f => by
        change Λ.val (r • f.toContinuousMap) = _
        exact map_smul Λ.val r f.toContinuousMap }
  have positive : ∀ f, 0 ≤ f → 0 ≤ L f := by
    intro f hf
    exact ge_of_tendsto (evalconv f.toContinuousMap)
      (Filter.Eventually.of_forall (fun n => integral_nonneg (fun x => hf x)))
  let ρ : Measure K := RealRMK.rieszMeasure positive
  have finite : IsFiniteMeasure ρ := by
    let one : CompactlySupportedContinuousMap K ℝ :=
      { toContinuousMap := ContinuousMap.const K (1:ℝ)
        hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
    have h := RealRMK.rieszMeasure_le_of_eq_one positive
      (f := one) (fun _ => zero_le_one) isCompact_univ (fun _ _ => rfl)
    exact ⟨lt_of_le_of_lt h (ENNReal.ofReal_lt_top)⟩
  let ν : FiniteMeasure K := ⟨ρ,finite⟩
  refine ⟨ν,φ,mono,FiniteMeasure.tendsto_of_forall_integral_tendsto ?_⟩
  intro f
  have representation : ∫ x, f x ∂(ν : Measure K) = Λ.val f.toContinuousMap :=
    RealRMK.integral_rieszMeasure positive
      { toContinuousMap := f.toContinuousMap
        hasCompactSupport' := HasCompactSupport.of_compactSpace _ }
  rw [representation]
  exact evalconv f.toContinuousMap

/-- Every actual prime of the closed band determines a point of the
compact rectangle; neither endpoint is removed. -/
def jointActualMarkedPoint (c t : ℝ) (tp : 0 < t) (w : ℕ → ℝ)
    (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1)
    (p : jointActualPrimeBand c 1 t) : JointActualRectangle c :=
  let hp := (joint_actual_prime_band_mem c 1 t p.val).mp p.property
  let pp : (0:ℝ) < p.val := by exact_mod_cast hp.1.pos
  (⟨log (p.val:ℝ)/t, by
    constructor
    · exact (le_div_iff₀ tp).mpr ((le_log_iff_exp_le pp).mpr hp.2.1)
    · exact (div_le_iff₀ tp).mpr (by
        simpa only [one_mul] using (log_le_iff_le_exp pp).mpr hp.2.2)⟩,
   ⟨w p.val, wp p.val p.property⟩)

/-- The exact full marked intensity measure in the source. -/
def jointActualMarkedIntensity (c t : ℝ) (tp : 0 < t) (w : ℕ → ℝ)
    (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1) :
    FiniteMeasure (JointActualRectangle c) :=
  ⟨∑ p : jointActualPrimeBand c 1 t,
    Real.toNNReal (1/(p.val:ℝ)) • Measure.dirac (jointActualMarkedPoint c t tp w wp p),
   by infer_instance⟩

theorem joint_actual_marked_intensity_integral (c t : ℝ) (tp : 0 < t)
    (w : ℕ → ℝ) (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1)
    (f : C(JointActualRectangle c, ℝ)) :
    (∫ z, f z ∂(jointActualMarkedIntensity c t tp w wp : Measure (JointActualRectangle c))) =
      ∑ p : jointActualPrimeBand c 1 t,
        (1/(p.val:ℝ))*f (jointActualMarkedPoint c t tp w wp p) := by
  change (∫ z, f z ∂(∑ p : jointActualPrimeBand c 1 t,
    Real.toNNReal (1/(p.val:ℝ)) • Measure.dirac (jointActualMarkedPoint c t tp w wp p))) = _
  rw [integral_finset_sum_measure (f := fun z => f z) (fun p _ => by
    simpa only [BoundedContinuousFunction.mkOfCompact_apply] using
      BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact f))]
  apply sum_congr rfl
  intro p _
  rw [integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 1/(p.val:ℝ))]

theorem joint_actual_marked_intensity_mass (c t : ℝ) (tp : 0 < t)
    (w : ℕ → ℝ) (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1) :
    (jointActualMarkedIntensity c t tp w wp : Measure (JointActualRectangle c)).real Set.univ =
      ∑ p ∈ jointActualPrimeBand c 1 t, 1/(p:ℝ) := by
  have h := joint_actual_marked_intensity_integral c t tp w wp (ContinuousMap.const _ 1)
  have total : (jointActualMarkedIntensity c t tp w wp :
      Measure (JointActualRectangle c)).real Set.univ =
        ∑ p : jointActualPrimeBand c 1 t, 1/(p.val:ℝ) := by
    simpa only [ContinuousMap.const_apply, integral_const, smul_eq_mul, mul_one] using h
  exact total.trans (Finset.sum_coe_sort (s := jointActualPrimeBand c 1 t)
    (f := fun p : ℕ => 1/(p:ℝ)))

/-- Extract an actual weakly convergent subsequence of full marked
intensities, for arbitrary changing prices. The limiting measure is
constructed from the prime sums; convergence is a conclusion. -/
theorem joint_actual_marked_subsequence (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1) :
    ∃ (ν : FiniteMeasure (JointActualRectangle c)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => jointActualMarkedIntensity c (t (φ n)) (tp (φ n))
        (w (φ n)) (wp (φ n))) atTop (𝓝 ν) ∧
      ∀ f : C(JointActualRectangle c, ℝ),
        Tendsto (fun n => ∑ p : jointActualPrimeBand c 1 (t (φ n)),
          (1/(p.val:ℝ))*f (jointActualMarkedPoint c (t (φ n)) (tp (φ n))
            (w (φ n)) (wp (φ n)) p)) atTop
              (𝓝 (∫ z, f z ∂(ν : Measure (JointActualRectangle c)))) := by
  let μ := fun n => jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n)
  have eventual : ∀ᶠ n in atTop,
      (∑ p ∈ jointActualPrimeBand c 1 (t n), 1/(p:ℝ)) ≤ log (1/c)+1 := by
    filter_upwards [grow.eventually (joint_actual_eventual_mass_bound c cp cu)] with n hn
    exact hn _ (Subset.refl _)
  obtain ⟨N,hN⟩ := eventually_atTop.mp eventual
  let C := max (log (1/c)+1) 0 +
    ∑ n ∈ range N, ∑ p ∈ jointActualPrimeBand c 1 (t n), 1/(p:ℝ)
  have nonneg (n : ℕ) : 0 ≤ ∑ p ∈ jointActualPrimeBand c 1 (t n), 1/(p:ℝ) :=
    sum_nonneg (fun _ _ => by positivity)
  have Cp : 0 ≤ C := add_nonneg (le_max_right _ _)
    (sum_nonneg (fun n _ => nonneg n))
  have mass (n : ℕ) : (μ n : Measure (JointActualRectangle c)).real Set.univ ≤ C := by
    rw [joint_actual_marked_intensity_mass]
    by_cases hn : N ≤ n
    · exact (hN n hn).trans ((le_max_left _ _).trans
        (le_add_of_nonneg_right (sum_nonneg (fun m _ => nonneg m))))
    · have lo := single_le_sum (fun m (_ : m ∈ range N) => nonneg m)
        (mem_range.mpr (by omega : n < N))
      exact lo.trans (le_add_of_nonneg_left (le_max_right _ _))
  obtain ⟨ν,φ,mono,conv⟩ := joint_actual_compact_measure_subsequence μ C Cp mass
  refine ⟨ν,φ,mono,conv,?_⟩
  intro f
  have h := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp conv
    (BoundedContinuousFunction.mkOfCompact f)
  simpa only [Function.comp_apply, μ, joint_actual_marked_intensity_integral,
    BoundedContinuousFunction.mkOfCompact_apply] using h

private theorem joint_actual_marked_intensity_apply (c t : ℝ) (tp : 0 < t)
    (w : ℕ → ℝ) (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1)
    (S : Set (JointActualRectangle c)) (sm : MeasurableSet S) : by
    classical
    exact (jointActualMarkedIntensity c t tp w wp : Measure (JointActualRectangle c)).real S =
      ∑ p : jointActualPrimeBand c 1 t,
        if jointActualMarkedPoint c t tp w wp p ∈ S then 1/(p.val:ℝ) else 0 := by
  classical
  change (∑ p : jointActualPrimeBand c 1 t,
    Real.toNNReal (1/(p.val:ℝ)) • Measure.dirac (jointActualMarkedPoint c t tp w wp p)).real S = _
  rw [measureReal_def, Measure.finset_sum_apply,
    ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  apply sum_congr rfl
  intro p _
  rw [Measure.smul_apply, Measure.dirac_apply' _ sm]
  by_cases h : jointActualMarkedPoint c t tp w wp p ∈ S
  · simp [h, ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul,
      Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 1/(p.val:ℝ))]
  · simp [h]

private theorem joint_actual_marked_interval_mass (c t : ℝ) (tp : 0 < t)
    (w : ℕ → ℝ) (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1)
    (a b : ℝ) (ca : c ≤ a) (bu : b ≤ 1) :
    (jointActualMarkedIntensity c t tp w wp : Measure (JointActualRectangle c)).real
      {z | a ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ b} =
      ∑ p ∈ jointActualPrimeBand a b t, 1/(p:ℝ) := by
  classical
  have measurable : MeasurableSet {z : JointActualRectangle c | a ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ b} :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)).measurableSet
  rw [joint_actual_marked_intensity_apply c t tp w wp _ measurable]
  trans (∑ p : jointActualPrimeBand c 1 t,
    if a ≤ log (p.val:ℝ)/t ∧ log (p.val:ℝ)/t ≤ b then 1/(p.val:ℝ) else 0)
  · apply Finset.sum_congr rfl
    intro p _
    by_cases h : a ≤ log (p.val:ℝ)/t ∧ log (p.val:ℝ)/t ≤ b
    · have h' : jointActualMarkedPoint c t tp w wp p ∈
          {z : JointActualRectangle c | a ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ b} := h
      rw [if_pos h', if_pos h]
    · have h' : jointActualMarkedPoint c t tp w wp p ∉
          {z : JointActualRectangle c | a ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ b} := h
      rw [if_neg h', if_neg h]
  rw [Finset.sum_coe_sort (s := jointActualPrimeBand c 1 t)
    (f := fun p : ℕ => if a ≤ log (p:ℝ)/t ∧ log (p:ℝ)/t ≤ b then 1/(p:ℝ) else 0)]
  have sub : jointActualPrimeBand a b t ⊆ jointActualPrimeBand c 1 t := by
    intro p hp
    obtain ⟨pp,lo,hi⟩ := (joint_actual_prime_band_mem a b t p).mp hp
    exact (joint_actual_prime_band_mem c 1 t p).mpr ⟨pp,
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ca tp.le)).trans lo,
      hi.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right bu tp.le))⟩
  have membership (p : ℕ) (hp : p ∈ jointActualPrimeBand c 1 t) :
      (a ≤ log (p:ℝ)/t ∧ log (p:ℝ)/t ≤ b) ↔ p ∈ jointActualPrimeBand a b t := by
    have pp := ((joint_actual_prime_band_mem c 1 t p).mp hp).1
    have pr : (0:ℝ) < p := by exact_mod_cast pp.pos
    rw [le_div_iff₀ tp,div_le_iff₀ tp,le_log_iff_exp_le pr,log_le_iff_le_exp pr,
      joint_actual_prime_band_mem]
    tauto
  have sets : (jointActualPrimeBand c 1 t).filter
      (fun p : ℕ => a ≤ log (p:ℝ)/t ∧ log (p:ℝ)/t ≤ b) = jointActualPrimeBand a b t := by
    ext p
    constructor
    · intro hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact (membership p hp).mp h
    · intro hp
      exact mem_filter.mpr ⟨sub hp,(membership p (sub hp)).mpr hp⟩
  rw [← sum_filter,sets]

private theorem joint_actual_marked_limit_mass (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (conv : Tendsto (fun n => jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n))
      atTop (𝓝 ν)) : (ν : Measure (JointActualRectangle c)).real Set.univ = log (1/c) := by
  have h := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp conv
    (BoundedContinuousFunction.const _ (1:ℝ))
  have h' : Tendsto (fun n => ∑ p ∈ jointActualPrimeBand c 1 (t n), 1/(p:ℝ))
      atTop (𝓝 ((ν : Measure (JointActualRectangle c)).real Set.univ)) := by
    simpa only [BoundedContinuousFunction.const_apply, integral_const,
      smul_eq_mul, mul_one, joint_actual_marked_intensity_mass] using h
  exact tendsto_nhds_unique h' ((joint_actual_prime_band_mass_limit c 1 cp cu.le).comp grow)

private theorem joint_actual_marked_limit_interval_lower (c : ℝ) (cp : 0 < c)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (conv : Tendsto (fun n => jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n))
      atTop (𝓝 ν)) (a b : ℝ) (ca : c ≤ a) (ab : a ≤ b) (bu : b ≤ 1) :
    log (b/a) ≤ (ν : Measure (JointActualRectangle c)).real
      {z | a ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ b} := by
  let S : Set (JointActualRectangle c) := {z | a ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ b}
  have closed : IsClosed S :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
  have masslim : Tendsto (fun n =>
      (jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n) :
        Measure (JointActualRectangle c)).real S)
      atTop (𝓝 (log (b/a))) := by
    simpa only [S,joint_actual_marked_interval_mass c _ _ _ _ a b ca bu] using
      (joint_actual_prime_band_mass_limit a b (cp.trans_le ca) ab).comp grow
  have lim : Tendsto (fun n =>
      (jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n) :
        Measure (JointActualRectangle c)) S)
      atTop (𝓝 (ENNReal.ofReal (log (b/a)))) := by
    simpa only [Function.comp_def, Measure.real,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] using
      (ENNReal.continuous_ofReal.tendsto _).comp masslim
  have lower := FiniteMeasure.limsup_measure_closed_le_of_tendsto conv closed
  rw [lim.limsup_eq] at lower
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp lower

/-- The first-coordinate distribution function of every extracted limit
is the Mertens distribution function on the closed interval. This identifies
the projection without making an assumption about the limiting prices. -/
theorem joint_actual_marked_limit_projection (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (conv : Tendsto (fun n => jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n))
      atTop (𝓝 ν)) (x : ℝ) (cx : c ≤ x) (xu : x ≤ 1) :
    (ν : Measure (JointActualRectangle c)).real {z | (z.1:ℝ) ≤ x} = log (x/c) := by
  let F : Set (JointActualRectangle c) := {z | (z.1:ℝ) ≤ x}
  have total := joint_actual_marked_limit_mass c cp cu t tp grow w wp ν conv
  have lo := joint_actual_marked_limit_interval_lower c cp t tp grow w wp ν conv c x le_rfl cx xu
  have Feq : {z : JointActualRectangle c | c ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ x} = F := by
    ext z
    exact and_iff_right z.1.property.1
  rw [Feq] at lo
  apply le_antisymm ?_ lo
  by_cases eq : x = 1
  · subst x
    have eq : F = Set.univ := Set.eq_univ_of_forall (fun z => z.1.property.2)
    simpa only [eq,total] using (le_refl (log (1/c)))
  have xl : x < 1 := lt_of_le_of_ne xu eq
  let y := fun n : ℕ => x+(1-x)*(1/((n:ℝ)+1))
  have yt : Tendsto y atTop (𝓝 x) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (1-x)).const_add x
  have yp (n : ℕ) : x < y n ∧ y n ≤ 1 := by
    have den : (1:ℝ) ≤ (n:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    have invp : (0:ℝ) < 1/((n:ℝ)+1) := by positivity
    have invu : (1:ℝ)/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr den
    dsimp [y]
    constructor
    · nlinarith [mul_pos (by linarith : 0 < 1-x) invp]
    · nlinarith
  have bound (n : ℕ) : (ν : Measure (JointActualRectangle c)).real F ≤ log (1/c)-log (1/y n) := by
    let G : Set (JointActualRectangle c) := {z | y n ≤ (z.1:ℝ) ∧ (z.1:ℝ) ≤ 1}
    have closed : IsClosed G :=
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst)).inter
        (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const)
    have dis : Disjoint F G := Set.disjoint_left.mpr (fun z hf hg =>
      (not_le_of_gt (yp n).1) (hg.1.trans hf))
    have add : (ν : Measure (JointActualRectangle c)).real F+
        (ν : Measure (JointActualRectangle c)).real G ≤
          (ν : Measure (JointActualRectangle c)).real Set.univ := by
      rw [← measureReal_union dis closed.measurableSet]
      exact measureReal_mono (Set.subset_univ _)
    have lower := joint_actual_marked_limit_interval_lower c cp t tp grow w wp ν conv
      (y n) 1 (cx.trans (yp n).1.le) (yp n).2 le_rfl
    linarith only [add,lower,total]
  have xp : 0 < x := cp.trans_le cx
  have lim : Tendsto (fun n => log (1/c)-log (1/y n)) atTop
      (𝓝 (log (1/c)-log (1/x))) :=
    tendsto_const_nhds.sub ((tendsto_const_nhds.div yt xp.ne').log (by positivity))
  have upper := ge_of_tendsto lim (Filter.Eventually.of_forall bound)
  have ident : log (1/c)-log (1/x) = log (x/c) := by
    rw [log_div one_ne_zero cp.ne',log_div one_ne_zero xp.ne',
      log_div xp.ne' cp.ne',log_one]
    ring
  simpa only [ident] using upper

/-- The unmarked location intensity from Section 3, as a measure on the real line. -/
def jointActualLocationIntensity (c : ℝ) : Measure ℝ :=
  (volume.restrict (Set.Icc c 1)).withDensity (fun x : ℝ => ENNReal.ofReal (x⁻¹))

private theorem joint_actual_location_integral (c x : ℝ) (cp : 0 < c) (cx : c ≤ x) :
    (∫⁻ y in Set.Icc c x, ENNReal.ofReal (y⁻¹)) = ENNReal.ofReal (log (x/c)) := by
  have integrable : IntegrableOn (fun y : ℝ => y⁻¹) (Set.Icc c x) :=
    (continuousOn_id.inv₀ (fun y hy => (cp.trans_le hy.1).ne')).integrableOn_Icc
  have nonneg : 0 ≤ᵐ[volume.restrict (Set.Icc c x)] (fun y : ℝ => y⁻¹) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun y hy => inv_nonneg.mpr (cp.le.trans hy.1))
  rw [← ofReal_integral_eq_lintegral_ofReal integrable nonneg,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le cx,
    integral_inv_of_pos cp (cp.trans_le cx)]

/-- The extracted first marginal is exactly `dx/x` on the closed band. -/
theorem joint_actual_marked_limit_projection_eq (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (conv : Tendsto (fun n => jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n))
      atTop (𝓝 ν)) :
    (ν : Measure (JointActualRectangle c)).map (fun z : JointActualRectangle c => (z.1:ℝ)) =
      jointActualLocationIntensity c := by
  apply Measure.ext_of_Iic
  intro x
  have measurable_location : Measurable (fun z : JointActualRectangle c => (z.1:ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).measurable
  rw [Measure.map_apply measurable_location measurableSet_Iic]
  change (ν : Measure (JointActualRectangle c)) {z | (z.1:ℝ) ≤ x} = _
  rw [jointActualLocationIntensity, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  by_cases xc : x < c
  · have empty : {z : JointActualRectangle c | (z.1:ℝ) ≤ x} = ∅ := by
      ext z
      refine ⟨fun hz => False.elim ((not_le_of_gt xc) (z.1.property.1.trans hz)), ?_⟩
      simp
    have inter : Set.Iic x ∩ Set.Icc c 1 = ∅ := by
      ext y
      refine ⟨fun hy => False.elim ((not_le_of_gt xc) (hy.2.1.trans hy.1)), ?_⟩
      simp
    simp only [empty, inter, Measure.restrict_empty, lintegral_zero_measure, measure_empty]
  have cx : c ≤ x := le_of_not_gt xc
  by_cases xu : x ≤ 1
  · have inter : Set.Iic x ∩ Set.Icc c 1 = Set.Icc c x := by
      ext y
      constructor
      · exact fun hy => ⟨hy.2.1,hy.1⟩
      · exact fun hy => ⟨hy.2,hy.1,hy.2.trans xu⟩
    rw [inter,joint_actual_location_integral c x cp cx]
    have h := joint_actual_marked_limit_projection c cp cu t tp grow w wp ν conv x cx xu
    rw [← ENNReal.ofReal_toReal (measure_ne_top (ν : Measure (JointActualRectangle c)) _)]
    exact congrArg ENNReal.ofReal h
  · have ux : 1 ≤ x := (lt_of_not_ge xu).le
    have full : {z : JointActualRectangle c | (z.1:ℝ) ≤ x} = Set.univ :=
      Set.eq_univ_of_forall (fun z => z.1.property.2.trans ux)
    have inter : Set.Iic x ∩ Set.Icc c 1 = Set.Icc c 1 :=
      Set.inter_eq_right.mpr (fun _ hy => hy.2.trans ux)
    rw [full,inter,joint_actual_location_integral c 1 cp cu.le,
      ← ENNReal.ofReal_toReal (measure_ne_top (ν : Measure (JointActualRectangle c)) Set.univ)]
    exact congrArg ENNReal.ofReal
      (joint_actual_marked_limit_mass c cp cu t tp grow w wp ν conv)

/-- The possible price atoms do not create atoms in the location coordinate. -/
theorem joint_actual_marked_limit_fiber_null (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (conv : Tendsto (fun n => jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n))
      atTop (𝓝 ν)) (x : ℝ) :
    (ν : Measure (JointActualRectangle c)) {z | (z.1:ℝ) = x} = 0 := by
  have marginal := joint_actual_marked_limit_projection_eq c cp cu t tp grow w wp ν conv
  have singleton : jointActualLocationIntensity c {x} = 0 := by
    rw [jointActualLocationIntensity, withDensity_apply _ (measurableSet_singleton x)]
    have null : (volume.restrict (Set.Icc c 1)) {x} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null Set.inter_subset_left (measure_singleton x)
    have zero : (volume.restrict (Set.Icc c 1)).restrict {x} = 0 :=
      Measure.restrict_eq_zero.mpr null
    rw [zero,lintegral_zero_measure]
  have h := congrArg (fun μ : Measure ℝ => μ {x}) marginal
  change (ν : Measure (JointActualRectangle c)).map
    (fun z : JointActualRectangle c => (z.1:ℝ)) {x} = jointActualLocationIntensity c {x} at h
  have measurable_location : Measurable (fun z : JointActualRectangle c => (z.1:ℝ)) :=
    (continuous_subtype_val.comp continuous_fst).measurable
  rw [Measure.map_apply measurable_location (measurableSet_singleton x),singleton] at h
  exact h

/-- The simplex boundary in (4) is null, including at the closed product cutoff. -/
theorem joint_actual_marked_limit_simplex_boundary_null (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (conv : Tendsto (fun n => jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n))
      atTop (𝓝 ν)) (j : ℕ) :
    (Measure.pi (fun _ : Fin j => (ν : Measure (JointActualRectangle c))))
      {z | ∑ i : Fin j, ((z i).1:ℝ) = 1} = 0 := by
  classical
  cases j with
  | zero => simp
  | succ j =>
    let S : Set (JointActualRectangle c × (Fin j → JointActualRectangle c)) :=
      {z | (z.1.1:ℝ) + ∑ i : Fin j, ((z.2 i).1:ℝ) = 1}
    have measurable : MeasurableSet S := by
      have continuous : Continuous (fun z : JointActualRectangle c ×
          (Fin j → JointActualRectangle c) =>
          (z.1.1:ℝ) + ∑ i : Fin j, ((z.2 i).1:ℝ)) :=
        (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).add
          (continuous_finset_sum _ (fun i _ => continuous_subtype_val.comp
            (continuous_fst.comp ((continuous_apply i).comp continuous_snd))))
      exact (isClosed_eq continuous continuous_const).measurableSet
    have null : (ν : Measure (JointActualRectangle c)).prod
        (Measure.pi (fun _ : Fin j => (ν : Measure (JointActualRectangle c)))) S = 0 := by
      rw [Measure.prod_apply_symm measurable]
      have sections (z : Fin j → JointActualRectangle c) :
          (ν : Measure (JointActualRectangle c)) ((fun a => (a,z)) ⁻¹' S) = 0 := by
        have eq : ((fun a => (a,z)) ⁻¹' S) =
            {a : JointActualRectangle c | (a.1:ℝ) = 1-∑ i : Fin j, ((z i).1:ℝ)} := by
          ext a
          change (a.1:ℝ) + _ = 1 ↔ (a.1:ℝ) = _
          constructor <;> intro h <;> linarith only [h]
        rw [eq]
        exact joint_actual_marked_limit_fiber_null c cp cu t tp grow w wp ν conv _
      simp only [sections,lintegral_zero]
    have transfer := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (j+1) => (ν : Measure (JointActualRectangle c))) 0).measure_preimage_equiv S
    have preimage : (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (j+1) => JointActualRectangle c) 0) ⁻¹' S =
        {z | ∑ i : Fin (j+1), ((z i).1:ℝ) = 1} := by
      ext z
      change (((z 0).1:ℝ) + ∑ i : Fin j,
        ((z ((0 : Fin (j+1)).succAbove i)).1:ℝ) = 1) ↔
          (∑ i : Fin (j+1), ((z i).1:ℝ)) = 1
      simp only [Fin.succAbove_zero,Fin.sum_univ_succ]
    rw [preimage,null] at transfer
    exact transfer

/-- The actual extraction and its identified first marginal, with no
convergence assumption on the changing price assignments. -/
theorem joint_actual_marked_subsequence_with_projection (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1) :
    ∃ (ν : FiniteMeasure (JointActualRectangle c)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => jointActualMarkedIntensity c (t (φ n)) (tp (φ n))
        (w (φ n)) (wp (φ n))) atTop (𝓝 ν) ∧
      (ν : Measure (JointActualRectangle c)).map (fun z : JointActualRectangle c => (z.1:ℝ)) =
        jointActualLocationIntensity c ∧
      (∃ κ : ProbabilityTheory.Kernel (Set.Icc c 1) (Set.Icc (0:ℝ) 1),
        ProbabilityTheory.IsMarkovKernel κ ∧
          (ν : Measure (JointActualRectangle c)).fst.compProd κ =
            (ν : Measure (JointActualRectangle c))) ∧
      ∀ j : ℕ, (Measure.pi (fun _ : Fin j => (ν : Measure (JointActualRectangle c))))
        {z | ∑ i : Fin j, ((z i).1:ℝ) = 1} = 0 := by
  obtain ⟨ν,φ,mono,conv,_⟩ := joint_actual_marked_subsequence c cp cu t tp grow w wp
  have grow' := grow.comp mono.tendsto_atTop
  have kernel : ∃ κ : ProbabilityTheory.Kernel (Set.Icc c 1) (Set.Icc (0:ℝ) 1),
      ProbabilityTheory.IsMarkovKernel κ ∧
        (ν : Measure (JointActualRectangle c)).fst.compProd κ =
          (ν : Measure (JointActualRectangle c)) := by
    letI : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0,by norm_num⟩⟩
    letI : StandardBorelSpace (Set.Icc (0:ℝ) 1) := measurableSet_Icc.standardBorel
    exact ⟨(ν : Measure (JointActualRectangle c)).condKernel,inferInstance,
      (ν : Measure (JointActualRectangle c)).disintegrate _⟩
  exact ⟨ν,φ,mono,conv,
    joint_actual_marked_limit_projection_eq c cp cu (t ∘ φ) (fun n => tp (φ n)) grow'
      (fun n => w (φ n)) (fun n => wp (φ n)) ν conv,
    kernel,
    joint_actual_marked_limit_simplex_boundary_null c cp cu (t ∘ φ) (fun n => tp (φ n)) grow'
      (fun n => w (φ n)) (fun n => wp (φ n)) ν conv⟩

end
end Erdos708
