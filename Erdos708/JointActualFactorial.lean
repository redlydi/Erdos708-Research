import Erdos708.JointActualLimits
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Fintype.Perm

namespace Erdos708
open Finset Filter Real MeasureTheory Topology
open scoped Topology ENNReal NNReal
noncomputable section

/-!
Source: `reports/05-global/erdos708-stage4-joint-threshold-duality.md`,
Section 3, (4), lines 51–55. The product argument uses finite sums of
coordinate products and uniform approximation. The arithmetic measures
retain the closed product cutoff; the limiting boundary has measure zero.
All statements in this module await the parent's CI checks.
-/

/-- The ordered product intensity before the arithmetic restrictions. -/
def jointActualProductIntensity (c : ℝ) (j : ℕ)
    (μ : FiniteMeasure (JointActualRectangle c)) :
    FiniteMeasure (Fin j → JointActualRectangle c) :=
  ⟨Measure.pi (fun _ : Fin j => μ.toMeasure), by infer_instance⟩

private theorem joint_actual_product_mass (c : ℝ) (j : ℕ)
    (μ : FiniteMeasure (JointActualRectangle c)) :
    (jointActualProductIntensity c j μ).toMeasure.real Set.univ =
      μ.toMeasure.real Set.univ ^ j := by
  change (Measure.pi (fun _ : Fin j => μ.toMeasure) Set.univ).toReal = _
  simp [measureReal_def, Measure.pi_univ,
    ENNReal.toReal_prod]

private theorem joint_actual_tensor_integral (c : ℝ) (j : ℕ)
    (μ : FiniteMeasure (JointActualRectangle c))
    (g : Fin j → C(JointActualRectangle c, ℝ)) :
    (∫ z, ∏ i, g i (z i) ∂(jointActualProductIntensity c j μ).toMeasure) =
      ∏ i, ∫ z, g i z ∂μ.toMeasure := by
  letI : MeasureSpace (JointActualRectangle c) := ⟨μ.toMeasure⟩
  letI : IsFiniteMeasure (volume : Measure (JointActualRectangle c)) := inferInstanceAs (IsFiniteMeasure μ.toMeasure)
  exact integral_fintype_prod_eq_prod (Fin j) (fun i z => g i z)

/-- Finite products preserve the weak convergence of the marked intensities.
This proves the product step rather than adding product convergence as input. -/
theorem joint_actual_product_weak_convergence (c : ℝ) (j : ℕ)
    (μ : ℕ → FiniteMeasure (JointActualRectangle c))
    (ν : FiniteMeasure (JointActualRectangle c)) (conv : Tendsto μ atTop (𝓝 ν)) :
    Tendsto (fun n => jointActualProductIntensity c j (μ n)) atTop
      (𝓝 (jointActualProductIntensity c j ν)) := by
  classical
  let K := JointActualRectangle c
  let tensor (g : Fin j → C(K, ℝ)) : C(Fin j → K, ℝ) :=
    ⟨fun z => ∏ i, g i (z i), continuous_finset_prod _
      (fun i _ => (g i).continuous.comp (continuous_apply i))⟩
  let V := Submodule.span ℝ (Set.range tensor)
  have vone : (1 : C(Fin j → K, ℝ)) ∈ V := by
    apply Submodule.subset_span
    exact ⟨fun _ => 1, by ext z; simp [tensor]⟩
  have vmul (f g : C(Fin j → K, ℝ)) (hf : f ∈ V) (hg : g ∈ V) : f*g ∈ V := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨a,rfl⟩ := hf
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨b,rfl⟩ := hg
        apply Submodule.subset_span
        exact ⟨fun i => a i*b i, by ext z; simp [tensor, prod_mul_distrib]⟩
      | zero => simpa using V.zero_mem
      | add g h _ _ ihg ihh => simpa [mul_add] using V.add_mem ihg ihh
      | smul r g _ ih => simpa [mul_smul_comm] using V.smul_mem r ih
    | zero => simpa using V.zero_mem
    | add f g _ _ ihf ihg => simpa [add_mul] using V.add_mem ihf ihg
    | smul r f _ ih => simpa [smul_mul_assoc] using V.smul_mem r ih
  let A := V.toSubalgebra vone vmul
  have sep : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hxy
    let g : Fin j → C(K, ℝ) := fun k =>
      if k = i then ⟨fun a => dist a (x i), continuous_id.dist continuous_const⟩ else 1
    refine ⟨tensor g, ⟨tensor g, Submodule.subset_span ⟨g,rfl⟩,rfl⟩, ?_⟩
    have value (z : Fin j → K) : tensor g z = dist (z i) (x i) := by
      change (∏ k, g k (z k)) = _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have e : (∏ k ∈ (Finset.univ.erase i), g k (z k)) = 1 :=
        Finset.prod_eq_one (fun k hk => by simp [g,Finset.ne_of_mem_erase hk])
      simp [g,e]
    rw [value,value,dist_self]
    exact (ne_of_gt (dist_pos.mpr hi.symm)).symm
  have integrable (ρ : FiniteMeasure (Fin j → K)) (f : C(Fin j → K, ℝ)) :
      Integrable (fun z => f z) ρ.toMeasure :=
    BoundedContinuousFunction.integrable ρ.toMeasure (BoundedContinuousFunction.mkOfCompact f)
  have converges (f : C(Fin j → K, ℝ)) (hf : f ∈ V) :
      Tendsto (fun n => ∫ z, f z ∂(jointActualProductIntensity c j (μ n)).toMeasure)
        atTop (𝓝 (∫ z, f z ∂(jointActualProductIntensity c j ν).toMeasure)) := by
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨g,rfl⟩ := hf
      change Tendsto (fun n => ∫ z, ∏ i, g i (z i) ∂(jointActualProductIntensity c j (μ n)).toMeasure) _
        (𝓝 (∫ z, ∏ i, g i (z i) ∂(jointActualProductIntensity c j ν).toMeasure))
      have H := tendsto_finset_prod Finset.univ (fun i (_ : i ∈ (Finset.univ : Finset (Fin j))) =>
        FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp conv
          (BoundedContinuousFunction.mkOfCompact (g i)))
      convert H using 1
      · funext n
        exact joint_actual_tensor_integral c j (μ n) g
      · congr 1
        exact joint_actual_tensor_integral c j ν g
    | zero => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) _ _)
    | add f g _ _ hf hg =>
      have h (ρ : FiniteMeasure (Fin j → K)) :
          (∫ z, (f+g) z ∂ρ.toMeasure) = (∫ z, f z ∂ρ.toMeasure) + ∫ z, g z ∂ρ.toMeasure :=
        integral_add (integrable ρ f) (integrable ρ g)
      have eh : (fun n => ∫ z, (f+g) z ∂(jointActualProductIntensity c j (μ n)).toMeasure) =
          fun n => (∫ z, f z ∂(jointActualProductIntensity c j (μ n)).toMeasure) +
            ∫ z, g z ∂(jointActualProductIntensity c j (μ n)).toMeasure := funext (fun n => h _)
      rw [eh,h]
      exact hf.add hg
    | smul r f _ hf =>
      simpa only [ContinuousMap.smul_apply,integral_smul] using hf.const_smul r
  have massconv : Tendsto (fun n => (μ n).toMeasure.real Set.univ)
      atTop (𝓝 (ν.toMeasure.real Set.univ)) := by
    have H := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp conv
      (BoundedContinuousFunction.const K (1:ℝ))
    change Tendsto (fun n => ∫ _ : K, (1:ℝ) ∂(μ n).toMeasure) _ (𝓝 (∫ _ : K, (1:ℝ) ∂ν.toMeasure)) at H
    have eq (ρ : FiniteMeasure K) : (∫ _ : K, (1:ℝ) ∂ρ.toMeasure) = ρ.toMeasure.real Set.univ := by
      rw [integral_const,smul_eq_mul,mul_one]
    convert H using 1
    · exact funext (fun n => (eq (μ n)).symm)
    · congr 1
      exact (eq ν).symm
  let M := ν.toMeasure.real Set.univ ^ j + 1
  have Mp : 0 < M := by dsimp [M]; positivity
  have masses : ∀ᶠ n in atTop,
      (jointActualProductIntensity c j (μ n)).toMeasure.real Set.univ < M := by
    simp only [joint_actual_product_mass]
    exact (massconv.pow j).eventually (gt_mem_nhds (by dsimp [M]; linarith))
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro f
  apply Metric.tendsto_nhds.mpr
  intro ε εp
  let δ := ε/(4*M)
  have δp : 0 < δ := div_pos εp (mul_pos (by norm_num) Mp)
  obtain ⟨g,hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      A sep f.toContinuousMap δ δp
  have gc := (Metric.tendsto_nhds.mp (converges g.val g.property))
    (ε/2) (by positivity)
  filter_upwards [masses,gc] with n hn hgn
  have error (ρ : FiniteMeasure (Fin j → K))
      (hm : ρ.toMeasure.real Set.univ ≤ M) :
      |(∫ z, f z ∂ρ.toMeasure) - ∫ z, g.val z ∂ρ.toMeasure| ≤ δ*M := by
    change |(∫ z, f.toContinuousMap z ∂ρ.toMeasure) - ∫ z, g.val z ∂ρ.toMeasure| ≤ δ*M
    rw [← integral_sub (integrable ρ f.toContinuousMap) (integrable ρ g.val)]
    have h := norm_integral_le_of_norm_le_const (μ := ρ.toMeasure)
      (Filter.Eventually.of_forall (fun z =>
        ((f.toContinuousMap-g.val).norm_coe_le_norm z).trans
          (by simpa only [norm_sub_rev] using hg.le)))
    simpa only [Real.norm_eq_abs] using
      h.trans (mul_le_mul_of_nonneg_left hm δp.le)
  have e₁ := error (jointActualProductIntensity c j (μ n)) hn.le
  have e₂ := error (jointActualProductIntensity c j ν)
    (by rw [joint_actual_product_mass]; dsimp [M]; linarith)
  rw [Real.dist_eq] at hgn ⊢
  have tri₁ := abs_add
    ((∫ z, f z ∂(jointActualProductIntensity c j (μ n)).toMeasure) -
      ∫ z, g.val z ∂(jointActualProductIntensity c j (μ n)).toMeasure)
    ((∫ z, g.val z ∂(jointActualProductIntensity c j (μ n)).toMeasure) -
      ∫ z, g.val z ∂(jointActualProductIntensity c j ν).toMeasure)
  have tri₂ := abs_add
    (((∫ z, f z ∂(jointActualProductIntensity c j (μ n)).toMeasure) -
      ∫ z, g.val z ∂(jointActualProductIntensity c j (μ n)).toMeasure) +
    ((∫ z, g.val z ∂(jointActualProductIntensity c j (μ n)).toMeasure) -
      ∫ z, g.val z ∂(jointActualProductIntensity c j ν).toMeasure))
    ((∫ z, g.val z ∂(jointActualProductIntensity c j ν).toMeasure) -
      ∫ z, f z ∂(jointActualProductIntensity c j ν).toMeasure)
  rw [abs_sub_comm] at e₂
  have scale : δ*M = ε/4 := by
    dsimp [δ]
    field_simp [Mp.ne'] <;> ring
  simp only [sub_add_sub_cancel] at tri₁ tri₂
  rw [scale] at e₁ e₂
  linarith

/-- The exact closed arithmetic simplex. -/
def jointActualClosedSimplex (c : ℝ) (j : ℕ) : Set (Fin j → JointActualRectangle c) :=
  {z | ∑ i, ((z i).1:ℝ) ≤ 1}

private theorem joint_actual_sum_continuous (c : ℝ) (j : ℕ) :
    Continuous (fun z : Fin j → JointActualRectangle c => ∑ i, ((z i).1:ℝ)) :=
  continuous_finset_sum _ (fun i _ => continuous_subtype_val.comp
    (continuous_fst.comp (continuous_apply i)))

private theorem joint_actual_simplex_measurable (c : ℝ) (j : ℕ) :
    MeasurableSet (jointActualClosedSimplex c j) :=
  (isClosed_le (joint_actual_sum_continuous c j) continuous_const).measurableSet

private def jointActualSimplexLower (c : ℝ) (j m : ℕ) :
    C(Fin j → JointActualRectangle c, ℝ) :=
  ⟨fun z => max 0 (min 1 (((m:ℝ)+1)*(1-∑ i, ((z i).1:ℝ)))), by
    exact continuous_const.max (continuous_const.min
      (continuous_const.mul (continuous_const.sub (joint_actual_sum_continuous c j))))⟩

private def jointActualSimplexUpper (c : ℝ) (j m : ℕ) :
    C(Fin j → JointActualRectangle c, ℝ) :=
  ⟨fun z => max 0 (min 1 (1+((m:ℝ)+1)*(1-∑ i, ((z i).1:ℝ)))), by
    exact continuous_const.max (continuous_const.min (continuous_const.add
      (continuous_const.mul (continuous_const.sub (joint_actual_sum_continuous c j)))))⟩

private theorem joint_actual_simplex_cutoff_bounds (c : ℝ) (j m : ℕ)
    (z : Fin j → JointActualRectangle c) :
    0 ≤ jointActualSimplexLower c j m z ∧
    jointActualSimplexLower c j m z ≤
      (jointActualClosedSimplex c j).indicator (fun _ => (1:ℝ)) z ∧
    (jointActualClosedSimplex c j).indicator (fun _ => (1:ℝ)) z ≤
      jointActualSimplexUpper c j m z ∧
    jointActualSimplexUpper c j m z ≤ 1 := by
  have mp : 0 ≤ (m:ℝ)+1 := by positivity
  by_cases hz : z ∈ jointActualClosedSimplex c j
  · have h : 0 ≤ ((m:ℝ)+1)*(1-∑ i, ((z i).1:ℝ)) :=
      mul_nonneg mp (sub_nonneg.mpr hz)
    simp only [Set.indicator_of_mem hz, jointActualSimplexLower,
      jointActualSimplexUpper, ContinuousMap.coe_mk]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _),
      (le_min (by norm_num) (by linarith)).trans (le_max_right _ _),
      max_le (by norm_num) (min_le_left _ _)⟩
  · have h : ((m:ℝ)+1)*(1-∑ i, ((z i).1:ℝ)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos mp (by
        have h : 1 < ∑ i, ((z i).1:ℝ) := lt_of_not_ge hz
        linarith)
    simp only [Set.indicator_of_not_mem hz, jointActualSimplexLower,
      jointActualSimplexUpper, ContinuousMap.coe_mk]
    exact ⟨le_max_left _ _, max_le le_rfl ((min_le_right _ _).trans h),
      le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- The diagonals removed from the ordered product are exactly repeated
logarithmic prime locations. -/
def jointActualRepeatedLocations (c : ℝ) (j : ℕ) : Set (Fin j → JointActualRectangle c) :=
  {z | ¬Function.Injective (fun i => ((z i).1:ℝ))}

private theorem joint_actual_repeated_measurable (c : ℝ) (j : ℕ) :
    MeasurableSet (jointActualRepeatedLocations c j) := by
  classical
  have eq : jointActualRepeatedLocations c j =
      ⋃ i : Fin j, ⋃ k : Fin j, {z | i ≠ k ∧ ((z i).1:ℝ) = ((z k).1:ℝ)} := by
    ext z
    simp only [jointActualRepeatedLocations, Set.mem_setOf_eq, Set.mem_iUnion,
      Function.not_injective_iff]
    aesop
  rw [eq]
  apply MeasurableSet.iUnion
  intro i
  apply MeasurableSet.iUnion
  intro k
  by_cases h : i = k
  · simp [h]
  · simpa [h] using
      (isClosed_eq (show Continuous (fun z : Fin j → JointActualRectangle c => ((z i).1:ℝ)) from
        continuous_subtype_val.comp (continuous_fst.comp (continuous_apply i)))
        (show Continuous (fun z : Fin j → JointActualRectangle c => ((z k).1:ℝ)) from
        continuous_subtype_val.comp (continuous_fst.comp (continuous_apply k)))).measurableSet

private theorem joint_actual_point_location_injective (c t : ℝ) (tp : 0 < t)
    (w : ℕ → ℝ) (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1) :
    Function.Injective (fun p : jointActualPrimeBand c 1 t =>
      ((jointActualMarkedPoint c t tp w wp p).1:ℝ)) := by
  intro p q eq
  have logeq : log (p.val:ℝ) = log (q.val:ℝ) := by
    have h := congrArg (fun x : ℝ => x*t) eq
    simpa only [jointActualMarkedPoint, div_mul_cancel₀ _ tp.ne'] using h
  have pp := ((joint_actual_prime_band_mem c 1 t p.val).mp p.property).1.pos
  have qp := ((joint_actual_prime_band_mem c 1 t q.val).mp q.property).1.pos
  apply Subtype.ext
  have pp' : (0:ℝ) < p.val := by exact_mod_cast pp
  have qp' : (0:ℝ) < q.val := by exact_mod_cast qp
  exact_mod_cast Real.log_injOn_pos pp' qp' logeq

private theorem joint_actual_location_atom (c t : ℝ) (tp : 0 < t)
    (w : ℕ → ℝ) (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1)
    (p : jointActualPrimeBand c 1 t) :
    (jointActualMarkedIntensity c t tp w wp).toMeasure.real
      {z | (z.1:ℝ) = ((jointActualMarkedPoint c t tp w wp p).1:ℝ)} = 1/(p.val:ℝ) := by
  classical
  have inj := joint_actual_point_location_injective c t tp w wp
  have eval (q : jointActualPrimeBand c 1 t) :
      Measure.dirac (jointActualMarkedPoint c t tp w wp q)
        {z | (z.1:ℝ) = ((jointActualMarkedPoint c t tp w wp p).1:ℝ)} =
          if q = p then 1 else 0 := by
    rw [Measure.dirac_apply]
    by_cases h : q = p
    · subst q; simp
    · simp [Set.indicator_apply, inj.ne h, h]
  change ((∑ q : jointActualPrimeBand c 1 t,
      Real.toNNReal (1/(q.val:ℝ)) • Measure.dirac (jointActualMarkedPoint c t tp w wp q))
      {z | (z.1:ℝ) = ((jointActualMarkedPoint c t tp w wp p).1:ℝ)}).toReal = _
  simp only [Measure.finset_sum_apply,
    Measure.smul_apply,eval,ENNReal.smul_def,smul_eq_mul]
  rw [ENNReal.toReal_sum (fun q _ => by by_cases h : q = p <;> simp [h])]
  rw [Finset.sum_eq_single p]
  · simp [Real.coe_toNNReal _ (by positivity : (0:ℝ) ≤ 1/(p.val:ℝ))]
  · intro q _ h
    simp [h]
  · simp

/-- Quantitative repeated-prime removal: every pair of coinciding coordinates
costs the actual sum of squared reciprocal primes. -/
theorem joint_actual_repeated_prime_mass_bound (c t : ℝ) (tp : 0 < t)
    (w : ℕ → ℝ) (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1) (j : ℕ) :
    (jointActualProductIntensity c j (jointActualMarkedIntensity c t tp w wp)).toMeasure.real
      (jointActualRepeatedLocations c j) ≤
      (j:ℝ)^2 * (∑ p ∈ jointActualPrimeBand c 1 t, (1/(p:ℝ))^2) *
        (∑ p ∈ jointActualPrimeBand c 1 t, 1/(p:ℝ))^(j-2) := by
  classical
  let μ := jointActualMarkedIntensity c t tp w wp
  let ρ := jointActualProductIntensity c j μ
  let M := μ.toMeasure.real Set.univ
  let fiber (p : jointActualPrimeBand c 1 t) : Set (JointActualRectangle c) :=
    {z | (z.1:ℝ) = ((jointActualMarkedPoint c t tp w wp p).1:ℝ)}
  let cylinder (i k : Fin j) (p : jointActualPrimeBand c 1 t) :
      Set (Fin j → JointActualRectangle c) :=
    if i = k then ∅ else Set.univ.pi (fun l => if l = i ∨ l = k then fiber p else Set.univ)
  have supported : ∀ᵐ z ∂μ.toMeasure, ∃ p : jointActualPrimeBand c 1 t, z ∈ fiber p := by
    rw [ae_iff]
    change (∑ p : jointActualPrimeBand c 1 t,
      Real.toNNReal (1/(p.val:ℝ)) • Measure.dirac (jointActualMarkedPoint c t tp w wp p)) _ = 0
    rw [Measure.finset_sum_apply]
    apply sum_eq_zero
    intro p _
    rw [Measure.smul_apply,Measure.dirac_apply]
    have hp : jointActualMarkedPoint c t tp w wp p ∉
        {z | ¬ ∃ q, z ∈ fiber q} := by
      exact fun h => h ⟨p,rfl⟩
    rw [Set.indicator_of_not_mem hp,smul_zero]
  have supportall : ∀ᵐ z ∂ρ.toMeasure,
      ∀ i, ∃ p : jointActualPrimeBand c 1 t, z i ∈ fiber p :=
    Filter.eventually_all.mpr (fun i =>
      (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin j => μ.toMeasure) (i := i)).eventually supported)
  have cover : jointActualRepeatedLocations c j ≤ᵐ[ρ.toMeasure]
      ⋃ i, ⋃ k, ⋃ p, cylinder i k p := by
    filter_upwards [supportall] with z hz
    intro bad
    obtain ⟨i,k,eq,ne⟩ := Function.not_injective_iff.mp bad
    obtain ⟨p,hp⟩ := hz i
    refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨p,?_⟩⟩⟩
    simp only [cylinder,if_neg ne,Set.mem_univ_pi]
    intro l
    by_cases h : l = i ∨ l = k
    · rw [if_pos h]
      rcases h with rfl | rfl
      · exact hp
      · exact eq.symm.trans hp
    · simp [h]
  have cylinder_mass (i k : Fin j) (p : jointActualPrimeBand c 1 t) :
      ρ.toMeasure.real (cylinder i k p) ≤ (1/(p.val:ℝ))^2*M^(j-2) := by
    by_cases h : i = k
    · simp only [cylinder,if_pos h,measureReal_empty]
      positivity
    · have hk : k ∈ (univ : Finset (Fin j)).erase i := mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩
      have fi : μ.toMeasure.real (fiber p) = 1/(p.val:ℝ) :=
        joint_actual_location_atom c t tp w wp p
      have eq : ρ.toMeasure.real (cylinder i k p) =
          (1/(p.val:ℝ))^2*M^(j-2) := by
        simp only [cylinder,if_neg h]
        change (Measure.pi (fun _ : Fin j => μ.toMeasure)
          (Set.univ.pi (fun l => if l = i ∨ l = k then fiber p else Set.univ))).toReal = _
        simp only [
          Measure.pi_pi,ENNReal.toReal_prod]
        change (∏ l : Fin j, μ.toMeasure.real
          (if l = i ∨ l = k then fiber p else Set.univ)) = _
        rw [← mul_prod_erase univ _ (mem_univ i),
          ← mul_prod_erase (univ.erase i) _ hk]
        simp only [ite_true,eq_self_iff_true,true_or,or_true,fi]
        have rest : (∏ l ∈ (univ.erase i).erase k,
            μ.toMeasure.real (if l = i ∨ l = k then fiber p else Set.univ)) = M^(j-2) := by
          have factors : ∀ l ∈ (univ.erase i).erase k,
              μ.toMeasure.real (if l = i ∨ l = k then fiber p else Set.univ) = M := by
            intro l hl
            have hli := (mem_erase.mp (mem_erase.mp hl).2).1
            have hlk := (mem_erase.mp hl).1
            simp [hli,hlk,M]
          rw [prod_congr rfl factors,prod_const,card_erase_of_mem hk,
            card_erase_of_mem (mem_univ i)]
          simp only [card_univ,Fintype.card_fin,Nat.sub_sub]
        rw [rest]
        ring
      exact eq.le
  have mono : ρ.toMeasure.real (jointActualRepeatedLocations c j) ≤
      ρ.toMeasure.real (⋃ i, ⋃ k, ⋃ p, cylinder i k p) :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae cover)
  have square : (∑ p : jointActualPrimeBand c 1 t, (1/(p.val:ℝ))^2) =
      ∑ p ∈ jointActualPrimeBand c 1 t, (1/(p:ℝ))^2 :=
    Finset.sum_coe_sort (s := jointActualPrimeBand c 1 t)
      (f := fun p : ℕ => (1/(p:ℝ))^2)
  have mass : M = ∑ p ∈ jointActualPrimeBand c 1 t, 1/(p:ℝ) :=
    joint_actual_marked_intensity_mass c t tp w wp
  calc
    _ ≤ ∑ i, ρ.toMeasure.real (⋃ k, ⋃ p, cylinder i k p) :=
      mono.trans (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ i, ∑ k, ∑ p, ρ.toMeasure.real (cylinder i k p) := by
      apply sum_le_sum; intro i _
      exact (measureReal_iUnion_fintype_le _).trans (sum_le_sum (fun k _ =>
        measureReal_iUnion_fintype_le _))
    _ ≤ ∑ _i : Fin j, ∑ _k : Fin j, ∑ p : jointActualPrimeBand c 1 t,
        (1/(p.val:ℝ))^2*M^(j-2) := by
      exact sum_le_sum (fun i _ => sum_le_sum (fun k _ => sum_le_sum
        (fun p _ => cylinder_mass i k p)))
    _ = _ := by
      simp only [← sum_mul,square,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,mass]
      ring

/-- Repeated-prime diagonal mass vanishes on the actual prime bands. -/
theorem joint_actual_repeated_prime_mass_limit (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1)
    (j : ℕ) :
    Tendsto (fun n => (jointActualProductIntensity c j
      (jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n))).toMeasure.real
        (jointActualRepeatedLocations c j)) atTop (𝓝 0) := by
  have square := joint_actual_reciprocal_square_limit c cp cu t grow
    (fun n => jointActualPrimeBand c 1 (t n)) (fun _ => Subset.rfl)
  have mass := (joint_actual_prime_band_mass_limit c 1 cp cu.le).comp grow
  have bound := (square.const_mul ((j:ℝ)^2)).mul (mass.pow (j-2))
  simp only [mul_zero,zero_mul] at bound
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => joint_actual_repeated_prime_mass_bound c (t n) (tp n) (w n) (wp n) j) bound

private theorem joint_actual_simplex_restricted_test (c : ℝ) (j : ℕ)
    (ρ : ℕ → FiniteMeasure (Fin j → JointActualRectangle c))
    (σ : FiniteMeasure (Fin j → JointActualRectangle c)) (conv : Tendsto ρ atTop (𝓝 σ))
    (boundary : σ.toMeasure {z | ∑ i, ((z i).1:ℝ) = 1} = 0)
    (f : C(Fin j → JointActualRectangle c, ℝ)) :
    Tendsto (fun n => ∫ z in jointActualClosedSimplex c j, f z ∂(ρ n).toMeasure)
      atTop (𝓝 (∫ z in jointActualClosedSimplex c j, f z ∂σ.toMeasure)) := by
  classical
  let S := jointActualClosedSimplex c j
  have Sm : MeasurableSet S := joint_actual_simplex_measurable c j
  let H (m : ℕ) := jointActualSimplexUpper c j m - jointActualSimplexLower c j m
  have Hb (m : ℕ) (z : Fin j → JointActualRectangle c) : 0 ≤ H m z ∧ H m z ≤ 1 := by
    obtain ⟨a,b,d,e⟩ := joint_actual_simplex_cutoff_bounds c j m z
    change 0 ≤ jointActualSimplexUpper c j m z - jointActualSimplexLower c j m z ∧
      jointActualSimplexUpper c j m z - jointActualSimplexLower c j m z ≤ 1
    constructor <;> linarith
  have Hlim : ∀ᵐ z ∂σ.toMeasure, Tendsto (fun m => H m z) atTop (𝓝 0) := by
    have ae : ∀ᵐ z ∂σ.toMeasure, (∑ i, ((z i).1:ℝ)) ≠ 1 := by
      rw [ae_iff]; simpa only [not_not] using boundary
    filter_upwards [ae] with z hz
    have hz' : (∑ i, ((z i).1:ℝ)) ≠ 1 := hz
    have natgrow : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    rcases lt_or_gt_of_ne hz' with h | h
    · have grow := (tendsto_const_mul_atTop_of_pos (sub_pos.mpr h)).mpr natgrow
      have ev : ∀ᶠ m : ℕ in atTop, 1 ≤ ((m:ℝ)+1)*(1-∑ i, ((z i).1:ℝ)) := by
        simpa only [mul_comm] using grow.eventually_ge_atTop 1
      apply tendsto_const_nhds.congr'
      filter_upwards [ev] with m hm
      simp [H,jointActualSimplexLower,jointActualSimplexUpper,
        min_eq_left hm,min_eq_left (by linarith : 1 ≤ 1+((m:ℝ)+1)*(1-∑ i, ((z i).1:ℝ)))]
    · have grow := (tendsto_const_mul_atBot_of_neg (sub_neg.mpr h)).mpr natgrow
      have ev : ∀ᶠ m : ℕ in atTop, ((m:ℝ)+1)*(1-∑ i, ((z i).1:ℝ)) ≤ -1 := by
        simpa only [mul_comm] using grow.eventually_le_atBot (-1)
      apply tendsto_const_nhds.congr'
      filter_upwards [ev] with m hm
      have a : min 1 (((m:ℝ)+1)*(1-∑ i, ((z i).1:ℝ))) ≤ 0 :=
        (min_le_right _ _).trans (by linarith)
      have b : min 1 (1+((m:ℝ)+1)*(1-∑ i, ((z i).1:ℝ))) ≤ 0 :=
        (min_le_right _ _).trans (by linarith)
      simp [H,jointActualSimplexLower,jointActualSimplexUpper,
        max_eq_left a,max_eq_left b]
  have IH : Tendsto (fun m => ∫ z, H m z ∂σ.toMeasure) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun m => (H m).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun m => Filter.Eventually.of_forall (fun z => by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (Hb m z).1] using (Hb m z).2)) Hlim
  have integrable (τ : FiniteMeasure (Fin j → JointActualRectangle c))
       (g : C(Fin j → JointActualRectangle c, ℝ)) : Integrable (fun z => g z) τ.toMeasure :=
    BoundedContinuousFunction.integrable τ.toMeasure (BoundedContinuousFunction.mkOfCompact g)
  have error (τ : FiniteMeasure (Fin j → JointActualRectangle c)) (m : ℕ) :
      |(∫ z in S, f z ∂τ.toMeasure) -
        ∫ z, (jointActualSimplexLower c j m*f) z ∂τ.toMeasure| ≤
        ‖f‖*(∫ z, H m z ∂τ.toMeasure) := by
    rw [← integral_indicator Sm,
      ← integral_sub ((integrable τ f).indicator Sm) (integrable τ _)]
    rw [← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_const_mul]
    apply integral_mono (((integrable τ f).indicator Sm).sub (integrable τ _)).norm
      ((integrable τ (H m)).const_mul ‖f‖)
    intro z
    obtain ⟨a,b,d,e⟩ := joint_actual_simplex_cutoff_bounds c j m z
    have ident : S.indicator (fun z => f z) z - (jointActualSimplexLower c j m*f) z =
        (S.indicator (fun _ => (1:ℝ)) z - jointActualSimplexLower c j m z)*f z := by
      by_cases hz : z ∈ S <;> simp [hz,ContinuousMap.mul_apply] <;> ring
    change ‖S.indicator (fun z => f z) z - (jointActualSimplexLower c j m*f) z‖ ≤ ‖f‖ * H m z
    rw [ident,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sub_nonneg.mpr b)]
    have nf : |f z| ≤ ‖f‖ := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm z
    change (S.indicator (fun _ => (1:ℝ)) z - jointActualSimplexLower c j m z) * |f z| ≤ ‖f‖ * H m z
    calc
      _ ≤ H m z * |f z| := mul_le_mul_of_nonneg_right (sub_le_sub_right d _) (abs_nonneg _)
      _ ≤ H m z * ‖f‖ := mul_le_mul_of_nonneg_left nf (Hb m z).1
      _ = _ := mul_comm _ _
  apply Metric.tendsto_nhds.mpr
  intro ε εp
  let η := ε/(8*(‖f‖+1))
  have ηp : 0 < η := by dsimp [η]; positivity
  obtain ⟨m,hm⟩ := ((IH.eventually (gt_mem_nhds ηp)).exists)
  have hc := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp conv
    (BoundedContinuousFunction.mkOfCompact (H m))
  have lc := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp conv
    (BoundedContinuousFunction.mkOfCompact (jointActualSimplexLower c j m*f))
  have evh := hc.eventually (gt_mem_nhds (lt_trans hm (by linarith : η < 2*η)))
  have evl := Metric.tendsto_nhds.mp lc (ε/2) (by positivity)
  filter_upwards [evh,evl] with n hn hl
  have e₁ := error (ρ n) m
  have e₂ := error σ m
  have tri₁ := abs_sub_le
    (∫ z in S, f z ∂(ρ n).toMeasure)
    (∫ z, (jointActualSimplexLower c j m*f) z ∂(ρ n).toMeasure)
    (∫ z, (jointActualSimplexLower c j m*f) z ∂σ.toMeasure)
  have tri₂ := abs_sub_le
    (∫ z in S, f z ∂(ρ n).toMeasure)
    (∫ z, (jointActualSimplexLower c j m*f) z ∂σ.toMeasure)
    (∫ z in S, f z ∂σ.toMeasure)
  have scale : η*(8*(‖f‖+1)) = ε := by
    dsimp [η]
    exact div_mul_cancel₀ _ (by positivity)
  rw [Real.dist_eq] at hl ⊢
  rw [abs_sub_comm] at e₂
  have ne : 0 ≤ ‖f‖ := norm_nonneg _
  simp only [BoundedContinuousFunction.mkOfCompact_apply] at hn hl
  change |(∫ z in S, f z ∂(ρ n).toMeasure) - ∫ z in S, f z ∂σ.toMeasure| < ε
  have h₁ := mul_le_mul_of_nonneg_left hn.le ne
  have h₂ := mul_le_mul_of_nonneg_left hm.le ne
  nlinarith only [e₁,e₂,tri₁,tri₂,scale,hl,h₁,h₂,ηp,ne]

/-- Ordered distinct-prime factorial measure with the exact closed cutoff. -/
def jointActualFactorialIntensity (c t : ℝ) (tp : 0 < t) (w : ℕ → ℝ)
    (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1) (j : ℕ) :
    FiniteMeasure (Fin j → JointActualRectangle c) :=
  ⟨(jointActualProductIntensity c j (jointActualMarkedIntensity c t tp w wp)).toMeasure.restrict
    (jointActualClosedSimplex c j ∩ (jointActualRepeatedLocations c j)ᶜ), by infer_instance⟩

/-- The strict-simplex measure in source formula (4). -/
def jointActualFactorialLimit (c : ℝ) (j : ℕ) (ν : FiniteMeasure (JointActualRectangle c)) :
    FiniteMeasure (Fin j → JointActualRectangle c) :=
  ⟨(jointActualProductIntensity c j ν).toMeasure.restrict
    {z | ∑ i, ((z i).1:ℝ) < 1}, by infer_instance⟩

private theorem joint_actual_product_atomic (c t : ℝ) (tp : 0 < t)
    (w : ℕ → ℝ) (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1) (j : ℕ) :
    (jointActualProductIntensity c j (jointActualMarkedIntensity c t tp w wp)).toMeasure =
      ∑ q : Fin j → jointActualPrimeBand c 1 t,
        (∏ i, Real.toNNReal (1/((q i).val:ℝ))) •
          Measure.dirac (fun i => jointActualMarkedPoint c t tp w wp (q i)) := by
  classical
  change Measure.pi _ = _
  apply Measure.pi_eq
  intro s hs
  change (∑ q : Fin j → jointActualPrimeBand c 1 t,
    ((∏ i, Real.toNNReal (1/((q i).val:ℝ))) • Measure.dirac (fun i => jointActualMarkedPoint c t tp w wp (q i)))) (Set.univ.pi s) =
      ∏ i, (∑ p : jointActualPrimeBand c 1 t, Real.toNNReal (1/(p.val:ℝ)) • Measure.dirac (jointActualMarkedPoint c t tp w wp p)) (s i)
  simp only [Measure.finset_sum_apply,Measure.smul_apply,Measure.dirac_apply,
    ENNReal.smul_def,smul_eq_mul,ENNReal.coe_finset_prod]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro q _
  by_cases h : ∀ i, jointActualMarkedPoint c t tp w wp (q i) ∈ s i
  · have hp : (fun i => jointActualMarkedPoint c t tp w wp (q i)) ∈ Set.univ.pi s :=
      fun i _ => h i
    simp only [Set.indicator_of_mem hp,Pi.one_apply,mul_one]
    apply prod_congr rfl
    intro i _
    rw [Set.indicator_of_mem (h i),Pi.one_apply,mul_one]
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hp : (fun i => jointActualMarkedPoint c t tp w wp (q i)) ∉ Set.univ.pi s := by
      intro hm; exact hi (hm i (Set.mem_univ _))
    rw [Set.indicator_of_not_mem hp,mul_zero]
    symm
    apply prod_eq_zero (mem_univ i)
    rw [Set.indicator_of_not_mem hi,mul_zero]

/-- For ordered actual prime tuples, the logarithmic and integer product
conditions agree, including equality at `exp t`. -/
theorem joint_actual_tuple_product_boundary (c t : ℝ) (tp : 0 < t)
    (w : ℕ → ℝ) (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1)
    (j : ℕ) (q : Fin j → jointActualPrimeBand c 1 t) :
    (fun i => jointActualMarkedPoint c t tp w wp (q i)) ∈ jointActualClosedSimplex c j ↔
      (∏ i, (q i).val) ≤ ⌊exp t⌋₊ := by
  have pp (i : Fin j) : (0:ℝ) < (q i).val := by
    exact_mod_cast ((joint_actual_prime_band_mem c 1 t (q i).val).mp (q i).property).1.pos
  have logprod := Real.log_prod univ (fun i => ((q i).val:ℝ)) (fun i _ => (pp i).ne')
  have prodpos : 0 < ∏ i, ((q i).val:ℝ) := prod_pos (fun i _ => pp i)
  change (∑ i, log ((q i).val:ℝ)/t) ≤ 1 ↔ _
  rw [← sum_div,div_le_iff₀ tp,one_mul,← logprod,log_le_iff_le_exp prodpos]
  have castprod : (∏ i, ((q i).val:ℝ)) = ((∏ i, (q i).val : ℕ):ℝ) := by norm_cast
  rw [castprod,← Nat.le_floor_iff (exp_pos t).le]

/-- The factorial measure is the weighted sum over ordered distinct actual
prime tuples with their exact integer product cutoff. -/
theorem joint_actual_factorial_integral (c t : ℝ) (tp : 0 < t)
    (w : ℕ → ℝ) (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1)
    (j : ℕ) (f : C(Fin j → JointActualRectangle c, ℝ)) :
    (∫ z, f z ∂(jointActualFactorialIntensity c t tp w wp j).toMeasure) =
      ∑ q : Fin j → jointActualPrimeBand c 1 t,
        if Function.Injective q ∧ (∏ i, (q i).val) ≤ ⌊exp t⌋₊ then
          (∏ i, 1/((q i).val:ℝ))*f (fun i => jointActualMarkedPoint c t tp w wp (q i))
        else 0 := by
  classical
  let E := jointActualClosedSimplex c j ∩ (jointActualRepeatedLocations c j)ᶜ
  have Em : MeasurableSet E := (joint_actual_simplex_measurable c j).inter
    (joint_actual_repeated_measurable c j).compl
  change (∫ z in E, f z ∂(jointActualProductIntensity c j
    (jointActualMarkedIntensity c t tp w wp)).toMeasure) = _
  rw [← integral_indicator Em,joint_actual_product_atomic]
  rw [integral_finset_sum_measure (f := E.indicator (fun z => f z)) (fun q _ => by
    simpa only [BoundedContinuousFunction.mkOfCompact_apply] using
      (BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact f)).indicator Em)]
  apply sum_congr rfl
  intro q _
  rw [integral_smul_nnreal_measure,integral_dirac,NNReal.smul_def,smul_eq_mul]
  have injective : Function.Injective (fun i =>
      ((jointActualMarkedPoint c t tp w wp (q i)).1:ℝ)) ↔ Function.Injective q := by
    have inj := joint_actual_point_location_injective c t tp w wp
    constructor
    · intro h a b hab; exact h (congrArg (fun p : jointActualPrimeBand c 1 t => ((jointActualMarkedPoint c t tp w wp p).1 : ℝ)) hab)
    · intro h; exact inj.comp h
  have mem : (fun i => jointActualMarkedPoint c t tp w wp (q i)) ∈ E ↔
      Function.Injective q ∧ (∏ i, (q i).val) ≤ ⌊exp t⌋₊ := by
    simp only [E,Set.mem_inter_iff,Set.mem_compl_iff,jointActualRepeatedLocations,
      Set.mem_setOf_eq,not_not,injective,joint_actual_tuple_product_boundary,and_comm]
  have weights : ((∏ i, Real.toNNReal (1/((q i).val:ℝ)) : ℝ≥0):ℝ) =
      ∏ i, 1/((q i).val:ℝ) := by
    rw [NNReal.coe_prod]
    apply prod_congr rfl
    intro i _
    exact Real.coe_toNNReal _ (by positivity)
  rw [weights]
  by_cases h : Function.Injective q ∧ (∏ i, (q i).val) ≤ ⌊exp t⌋₊
  · rw [if_pos h,Set.indicator_of_mem (mem.mpr h)]
  · rw [if_neg h,Set.indicator_of_not_mem (fun hx => h (mem.mp hx)),mul_zero]

/-- Formula (4), along any actual subsequence supplied by the extraction
theorem: product convergence, diagonal removal and boundary restriction are
all proved here from weak convergence of the single marked intensity. -/
theorem joint_actual_factorial_weak_convergence (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (conv : Tendsto (fun n => jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n))
      atTop (𝓝 ν)) (j : ℕ) :
    Tendsto (fun n => jointActualFactorialIntensity c (t n) (tp n) (w n) (wp n) j)
      atTop (𝓝 (jointActualFactorialLimit c j ν)) := by
  classical
  let ρ (n : ℕ) := jointActualProductIntensity c j
    (jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n))
  let σ := jointActualProductIntensity c j ν
  let S := jointActualClosedSimplex c j
  let B := jointActualRepeatedLocations c j
  have Sm : MeasurableSet S := joint_actual_simplex_measurable c j
  have Bm : MeasurableSet B := joint_actual_repeated_measurable c j
  have boundary := joint_actual_marked_limit_simplex_boundary_null c cp cu t tp grow w wp ν conv j
  have strict : S =ᵐ[σ.toMeasure] {z | ∑ i, ((z i).1:ℝ) < 1} := by
    have ae : ∀ᵐ z ∂σ.toMeasure, (∑ i, ((z i).1:ℝ)) ≠ 1 := by
      rw [ae_iff]; simpa only [not_not] using boundary
    filter_upwards [ae] with z hz
    apply propext
    change (∑ i, ((z i).1:ℝ)) ≤ 1 ↔ (∑ i, ((z i).1:ℝ)) < 1
    exact le_iff_lt_or_eq.trans (or_iff_left hz)
  apply FiniteMeasure.tendsto_of_forall_integral_tendsto
  intro f
  have full := joint_actual_simplex_restricted_test c j ρ σ
    (joint_actual_product_weak_convergence c j _ ν conv) boundary f.toContinuousMap
  have mass := joint_actual_repeated_prime_mass_limit c cp cu t tp grow w wp j
  have difference : Tendsto (fun n =>
      (∫ z in S, f z ∂(ρ n).toMeasure) -
      ∫ z, f z ∂(jointActualFactorialIntensity c (t n) (tp n) (w n) (wp n) j).toMeasure)
      atTop (𝓝 0) := by
    have major := mass.mul_const ‖f‖
    simp only [zero_mul] at major
    apply squeeze_zero_norm _ major
    intro n
    have h := norm_integral_sub_setIntegral_le (μ := (ρ n).toMeasure.restrict S)
      (Filter.Eventually.of_forall (fun z => f.norm_coe_le_norm z)) Bm.compl
      ((BoundedContinuousFunction.integrable (ρ n).toMeasure f).restrict)
    have mono : ((ρ n).toMeasure.restrict S).real B ≤ (ρ n).toMeasure.real B := by
      rw [measureReal_restrict_apply Bm]
      exact measureReal_mono Set.inter_subset_left
    have hm := mul_le_mul_of_nonneg_right mono (norm_nonneg f)
    rw [compl_compl] at h
    simpa only [Measure.restrict_restrict Bm.compl,Set.inter_comm,
      compl_compl,jointActualFactorialIntensity,ρ,S,B] using h.trans hm
  change Tendsto (fun n => ∫ z in S, f z ∂(ρ n).toMeasure) atTop (𝓝 (∫ z in S, f z ∂σ.toMeasure)) at full
  have result := full.sub difference
  simp only [sub_sub_cancel,sub_zero] at result
  have limident : σ.toMeasure.restrict S =
      (jointActualFactorialLimit c j ν).toMeasure := Measure.restrict_congr_set strict
  simpa only [limident] using result

/-- The continuous ordered-coordinate version of the source's `Δ_D L`,
with its original lower-hinge threshold `d+1`. -/
def jointActualDeltaPrice (c : ℝ) (j : ℕ) (d : ℝ) :
    C(Fin j → JointActualRectangle c, ℝ) := by
  classical
  refine ⟨fun z => ∑ E ∈ (univ : Finset (Fin j)).powerset,
    (-1:ℝ)^(j-E.card)*max ((∑ i ∈ E, ((z i).2:ℝ))-d-1) 0, ?_⟩
  apply continuous_finset_sum
  intro E _
  exact continuous_const.mul ((((continuous_finset_sum E (fun i _ =>
    continuous_subtype_val.comp (continuous_snd.comp (continuous_apply i)))).sub
      continuous_const).sub continuous_const).max continuous_const)

/-- The moving threshold estimate is uniform on all price tuples at each
fixed order, including zero marks and both price endpoints. -/
theorem joint_actual_tuple_delta_threshold (c : ℝ) (j : ℕ) (d e : ℝ)
    (z : Fin j → JointActualRectangle c) :
    |jointActualDeltaPrice c j d z-jointActualDeltaPrice c j e z| ≤
      (2:ℝ)^j*|d-e| := by
  classical
  simp only [jointActualDeltaPrice, ContinuousMap.coe_mk]
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _E ∈ (univ : Finset (Fin j)).powerset, |d-e| := by
      apply sum_le_sum
      intro E _
      rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      have a := le_abs_self (d-e)
      have b := neg_abs_le (d-e)
      apply abs_le.mpr
      simp only [max_def]
      split_ifs <;> constructor <;> linarith
    _ = _ := by
      simp only [sum_const,card_powerset,card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

private theorem joint_actual_tuple_delta (c t : ℝ) (tp : 0 < t)
    (w : ℕ → ℝ) (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1)
    (j : ℕ) (d : ℝ) (q : Fin j → jointActualPrimeBand c 1 t)
    (inj : Function.Injective q) :
    jointActualDeltaPrice c j d (fun i => jointActualMarkedPoint c t tp w wp (q i)) =
      maskDelta (fun B => max (B.sum w-d-1) 0)
        (univ.image (fun i => (q i).val)) := by
  classical
  let r : Fin j → ℕ := fun i => (q i).val
  have ri : Function.Injective r := Subtype.val_injective.comp inj
  have card : (univ.image r).card = j := by
    rw [card_image_of_injective _ ri]
    simp
  change (∑ E ∈ (univ : Finset (Fin j)).powerset,
    (-1:ℝ)^(j-E.card)*max ((∑ i ∈ E, w (r i))-d-1) 0) = _
  unfold maskDelta
  apply sum_bij (fun E _ => E.image r)
  · intro E hE
    exact mem_powerset.mpr (image_subset_image (mem_powerset.mp hE))
  · intro E _ F _ h
    exact (Finset.image_injective ri) h
  · intro B hB
    let E := univ.filter (fun i => r i ∈ B)
    have image : E.image r = B := by
      ext p
      constructor
      · intro hp
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
        exact (mem_filter.mp hi).2
      · intro hp
        obtain ⟨i,hi,eq⟩ := mem_image.mp ((mem_powerset.mp hB) hp)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by change (q i).val ∈ B; exact eq.symm ▸ hp⟩,eq⟩
    exact ⟨E,mem_powerset.mpr (filter_subset _ _),image⟩
  · intro E _
    rw [card,card_image_of_injective _ ri]
    change _ = (-1:ℝ)^(j-E.card)*max ((∑ p ∈ E.image r, w p)-d-1) 0
    rw [sum_image ri.injOn]

/-- The only counting step needed to divide the ordered prime tuples by
`j!`: each prime mask of cardinality `j` has exactly `j!` enumerations. -/
private theorem joint_actual_ordered_mask_sum (P : Finset ℕ) (j : ℕ)
    (a : Finset ℕ → ℝ) :
    (∑ q : Fin j → P,
      if Function.Injective q then a (univ.image (fun i => (q i).val)) else 0) =
      (j.factorial:ℝ)*(∑ D ∈ P.powersetCard j, a D) := by
  classical
  let Q := (univ : Finset (Fin j → P)).filter Function.Injective
  let im (q : Fin j → P) := univ.image (fun i => (q i).val)
  have maps (q : Fin j → P) (hq : q ∈ Q) : im q ∈ P.powersetCard j := by
    have qi := (mem_filter.mp hq).2
    apply mem_powersetCard.mpr
    constructor
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact (q i).property
    · dsimp [im]
      have qi' : Function.Injective (fun i : Fin j => (q i).val) := fun _ _ h => qi (Subtype.ext h)
      rw [card_image_of_injective _ qi']
      simp
  have fiber (D : Finset ℕ) (hd : D ∈ P.powersetCard j) :
      (Q.filter (fun q => im q = D)).card = j.factorial := by
    obtain ⟨ds,dc⟩ := mem_powersetCard.mp hd
    let T := Q.filter (fun q => im q = D)
    have qi (q : T) : Function.Injective q.val :=
      (mem_filter.mp (mem_filter.mp q.property).1).2
    have qe (q : T) : im q.val = D := (mem_filter.mp q.property).2
    let forward (q : T) : Fin j ≃ D := Equiv.ofBijective
      (fun i => ⟨(q.val i).val, by
        rw [← qe q]
        exact mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
      ⟨by
        intro i k h
        exact qi q (Subtype.ext (congrArg (fun p : D => p.val) h)), by
        intro p
        have hp : p.val ∈ im q.val := (qe q).symm ▸ p.property
        obtain ⟨i,_,hi⟩ := mem_image.mp hp
        exact ⟨i,Subtype.ext hi⟩⟩
    let r (e : Fin j ≃ D) : Fin j → P := fun i => ⟨(e i).val,ds (e i).property⟩
    have ri (e : Fin j ≃ D) : Function.Injective (r e) := by
      intro i k h
      exact e.injective (Subtype.ext (congrArg (fun p : P => p.val) h))
    have re (e : Fin j ≃ D) : im (r e) = D := by
      ext p
      constructor
      · intro hp
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        exact (e i).property
      · intro hp
        obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
        exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
    let equiv : T ≃ (Fin j ≃ D) :=
      { toFun := forward
        invFun := fun e => ⟨r e,mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,ri e⟩,re e⟩⟩
        left_inv := by
          intro q
          apply Subtype.ext
          funext i
          apply Subtype.ext
          rfl
        right_inv := by
          intro e
          ext i
          rfl }
    have eqcard : Fintype.card (Fin j) = Fintype.card D := by simp [dc]
    have count := (Fintype.card_congr equiv).trans
      (Fintype.card_equiv (Fintype.equivOfCardEq eqcard))
    simpa only [Fintype.card_coe,Fintype.card_fin,T] using count
  have restrict : (∑ q : Fin j → P,
      if Function.Injective q then a (im q) else 0) = ∑ q ∈ Q, a (im q) := by
    simp only [Q,sum_filter]
  rw [restrict,← sum_fiberwise_of_maps_to maps]
  calc
    _ = ∑ D ∈ P.powersetCard j, (j.factorial:ℝ)*a D := by
      apply sum_congr rfl
      intro D hd
      calc
        _ = ∑ _q ∈ Q.filter (fun q => im q = D), a D := by
          apply sum_congr rfl
          intro q hq
          rw [(mem_filter.mp hq).2]
        _ = _ := by rw [sum_const,nsmul_eq_mul,fiber D hd]
    _ = _ := (mul_sum _ _ _).symm

/-- Exact passage from the factorial test to the unordered prime-mask term
of the inverse functional, including the closed integer-product boundary. -/
theorem joint_actual_factorial_price_rank (c t : ℝ) (tp : 0 < t)
    (w : ℕ → ℝ) (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1)
    (j : ℕ) (d : ℝ) :
    (∫ z, jointActualDeltaPrice c j d z ∂(jointActualFactorialIntensity c t tp w wp j).toMeasure) /
        (j.factorial:ℝ) =
      ∑ D ∈ ((jointActualPrimeBand c 1 t).powersetCard j).filter
          (fun D => D.prod id ≤ ⌊exp t⌋₊),
        maskDelta (fun B => max (B.sum w-d-1) 0) D / ((D.prod id:ℕ):ℝ) := by
  classical
  let a (D : Finset ℕ) := if D.prod id ≤ ⌊exp t⌋₊ then
    maskDelta (fun B => max (B.sum w-d-1) 0) D / ((D.prod id:ℕ):ℝ) else 0
  have ordered : (∫ z, jointActualDeltaPrice c j d z
      ∂(jointActualFactorialIntensity c t tp w wp j).toMeasure) =
      (j.factorial:ℝ)*(∑ D ∈ (jointActualPrimeBand c 1 t).powersetCard j, a D) := by
    rw [joint_actual_factorial_integral]
    refine Eq.trans ?_ (joint_actual_ordered_mask_sum _ j a)
    apply sum_congr rfl
    intro q _
    by_cases hq : Function.Injective q
    · let D := univ.image (fun i => (q i).val)
      have ri : Function.Injective (fun i => (q i).val) := Subtype.val_injective.comp hq
      have product : D.prod id = ∏ i, (q i).val := by
        dsimp [D]
        rw [prod_image ri.injOn]
        rfl
      have weight : (∏ i, 1/((q i).val:ℝ)) = 1/((D.prod id:ℕ):ℝ) := by
        rw [product,Nat.cast_prod]
        simp only [one_div,prod_inv_distrib]
      have delta := joint_actual_tuple_delta c t tp w wp j d q hq
      by_cases hf : D.prod id ≤ ⌊exp t⌋₊
      · have ok : Function.Injective q ∧ (∏ i, (q i).val) ≤ ⌊exp t⌋₊ := ⟨hq,product ▸ hf⟩
        rw [if_pos ok,if_pos hq,delta,weight]
        change (1/((D.prod id:ℕ):ℝ))*maskDelta (fun B => max (B.sum w-d-1) 0) D = a D
        dsimp only [a]
        rw [if_pos hf]
        ring
      · have infeasible : ¬(∏ i, (q i).val) ≤ ⌊exp t⌋₊ := by rwa [← product]
        have no : ¬(Function.Injective q ∧ (∏ i, (q i).val) ≤ ⌊exp t⌋₊) := fun h => infeasible h.2
        rw [if_neg no,if_pos hq]
        change 0 = a D
        dsimp only [a]
        rw [if_neg hf]
    · have no : ¬(Function.Injective q ∧ (∏ i, (q i).val) ≤ ⌊exp t⌋₊) := fun h => hq h.1
      rw [if_neg no,if_neg hq]
  rw [ordered]
  have nonzero : (j.factorial:ℝ) ≠ 0 := by positivity
  rw [mul_div_cancel_left₀ _ nonzero]
  exact (sum_filter (s := (jointActualPrimeBand c 1 t).powersetCard j) _ _).symm

/-- The original closed feasible region has the stated floor cutoff; no
strictness is imposed when `1/c` is an integer. -/
theorem joint_actual_factorial_order_bound (c : ℝ) (cp : 0 < c) (j : ℕ)
    (z : Fin j → JointActualRectangle c) (hz : z ∈ jointActualClosedSimplex c j) :
    j ≤ ⌊1/c⌋₊ := by
  have lower : (j:ℝ)*c ≤ ∑ i, ((z i).1:ℝ) := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      sum_le_sum (s := (univ : Finset (Fin j)))
      (fun i _ => (z i).1.property.1)
  exact Nat.le_floor ((le_div_iff₀ cp).mpr (lower.trans hz))

/-- Source line 55: the exact inverse hinge is the finite factorial sum,
with the original `1/j!` and every order from zero to `floor(1/c)`. -/
theorem joint_actual_inverse_factorial_expansion (c t : ℝ) (cp : 0 < c) (tp : 0 < t)
    (w : ℕ → ℝ) (wp : ∀ p ∈ jointActualPrimeBand c 1 t, 0 ≤ w p ∧ w p ≤ 1) (d : ℝ) :
    (∑ D ∈ (jointActualPrimeBand c 1 t).powerset.filter (fun D => D.prod id ≤ ⌊exp t⌋₊),
      maskDelta (fun B => max (B.sum w-d-1) 0) D / ((D.prod id:ℕ):ℝ)) =
      ∑ j ∈ range (⌊1/c⌋₊+1),
        (∫ z, jointActualDeltaPrice c j d z
          ∂(jointActualFactorialIntensity c t tp w wp j).toMeasure)/(j.factorial:ℝ) := by
  rw [joint_actual_inverse_by_rank c t cp tp _ Subset.rfl]
  apply sum_congr rfl
  intro j _
  exact (joint_actual_factorial_price_rank c t tp w wp j d).symm

/-- The continuous price test in (4) permits the threshold to move along
the subsequence. Its error uses the actual factorial mass. -/
theorem joint_actual_factorial_price_limit (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (conv : Tendsto (fun n => jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n))
      atTop (𝓝 ν)) (j : ℕ) (d : ℕ → ℝ) (d₀ : ℝ) (dc : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => (∫ z, jointActualDeltaPrice c j (d n) z
        ∂(jointActualFactorialIntensity c (t n) (tp n) (w n) (wp n) j).toMeasure) /
          (j.factorial:ℝ)) atTop
      (𝓝 ((∫ z, jointActualDeltaPrice c j d₀ z ∂(jointActualFactorialLimit c j ν).toMeasure) /
        (j.factorial:ℝ))) := by
  let F (n : ℕ) := jointActualFactorialIntensity c (t n) (tp n) (w n) (wp n) j
  let L := jointActualFactorialLimit c j ν
  have fc : Tendsto F atTop (𝓝 L) :=
    joint_actual_factorial_weak_convergence c cp cu t tp grow w wp ν conv j
  have fixed := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp fc
    (BoundedContinuousFunction.mkOfCompact (jointActualDeltaPrice c j d₀))
  have mass : Tendsto (fun n => (F n).toMeasure.real Set.univ)
      atTop (𝓝 (L.toMeasure.real Set.univ)) := by
    simpa using FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp fc
      (BoundedContinuousFunction.const (Fin j → JointActualRectangle c) (1:ℝ))
  have threshold : Tendsto (fun n => |d n-d₀|) atTop (𝓝 0) := by
    simpa only [sub_self,abs_zero] using (dc.sub (tendsto_const_nhds : Tendsto (fun _ : ℕ => d₀) atTop (𝓝 d₀))).abs
  have major := (threshold.const_mul ((2:ℝ)^j)).mul mass
  simp only [mul_zero,zero_mul] at major
  have error : Tendsto (fun n => (∫ z, jointActualDeltaPrice c j (d n) z ∂(F n).toMeasure)-
      ∫ z, jointActualDeltaPrice c j d₀ z ∂(F n).toMeasure) atTop (𝓝 0) := by
    apply squeeze_zero_norm _ major
    intro n
    have hi (r : ℝ) : Integrable (fun z => jointActualDeltaPrice c j r z) (F n).toMeasure := by
      simpa only [BoundedContinuousFunction.mkOfCompact_apply] using (BoundedContinuousFunction.integrable (F n).toMeasure (BoundedContinuousFunction.mkOfCompact (jointActualDeltaPrice c j r)))
    rw [← integral_sub (hi (d n)) (hi d₀)]
    apply norm_integral_le_of_norm_le_const
    exact Filter.Eventually.of_forall (fun z => by
      simpa only [Real.norm_eq_abs] using joint_actual_tuple_delta_threshold c j (d n) d₀ z)
  have result := error.add fixed
  simp only [sub_add_cancel,zero_add,BoundedContinuousFunction.mkOfCompact_apply] at result
  exact result.div_const _

/-- The inverse functional limit asserted in source line 55. This is an
actual prime-mask sum with no diagonal or high-order remainder. -/
theorem joint_actual_inverse_hinge_limit (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (conv : Tendsto (fun n => jointActualMarkedIntensity c (t n) (tp n) (w n) (wp n))
      atTop (𝓝 ν)) (d : ℕ → ℝ) (d₀ : ℝ) (dc : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => ∑ D ∈ (jointActualPrimeBand c 1 (t n)).powerset.filter
        (fun D => D.prod id ≤ ⌊exp (t n)⌋₊),
      maskDelta (fun B => max (B.sum (w n)-d n-1) 0) D / ((D.prod id:ℕ):ℝ)) atTop
      (𝓝 (∑ j ∈ range (⌊1/c⌋₊+1),
        (∫ z, jointActualDeltaPrice c j d₀ z ∂(jointActualFactorialLimit c j ν).toMeasure) /
          (j.factorial:ℝ))) := by
  have result := tendsto_finset_sum (range (⌊1/c⌋₊+1)) (fun j _ =>
    joint_actual_factorial_price_limit c cp cu t tp grow w wp ν conv j d d₀ dc)
  exact result.congr' (Filter.Eventually.of_forall (fun n =>
    (joint_actual_inverse_factorial_expansion c (t n) cp (tp n) (w n) (wp n) (d n)).symm))

/-- Zero marking transfers the same limit to any actual active prime set.
The full-band intensity in the premise is the zero extension, exactly as
in source line 47. -/
theorem joint_actual_active_inverse_hinge_limit (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (P : ℕ → Finset ℕ) (sub : ∀ n, P n ⊆ jointActualPrimeBand c 1 (t n))
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n),
      0 ≤ (if p ∈ P n then w n p else 0) ∧ (if p ∈ P n then w n p else 0) ≤ 1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (conv : Tendsto (fun n => jointActualMarkedIntensity c (t n) (tp n)
      (fun p => if p ∈ P n then w n p else 0) (wp n)) atTop (𝓝 ν))
    (d : ℕ → ℝ) (d₀ : ℝ) (dc : Tendsto d atTop (𝓝 d₀)) :
    Tendsto (fun n => ∑ D ∈ (P n).powerset.filter (fun D => D.prod id ≤ ⌊exp (t n)⌋₊),
      maskDelta (fun B => max (B.sum (w n)-d n-1) 0) D / ((D.prod id:ℕ):ℝ)) atTop
      (𝓝 (∑ j ∈ range (⌊1/c⌋₊+1),
        (∫ z, jointActualDeltaPrice c j d₀ z ∂(jointActualFactorialLimit c j ν).toMeasure) /
          (j.factorial:ℝ))) := by
  have result := joint_actual_inverse_hinge_limit c cp cu t tp grow
    (fun n p => if p ∈ P n then w n p else 0) wp ν conv d d₀ dc
  exact result.congr' (Filter.Eventually.of_forall (fun n =>
    joint_actual_zero_mark_inverse_hinge (P n) (jointActualPrimeBand c 1 (t n))
      (sub n) (w n) (d n) ⌊exp (t n)⌋₊))

/-- Source lines 47 and 51–55 together: the weak intensity limit and the
threshold limit are extracted from the actual data, and yield (4) at every
order and the finite-difference inverse limit along one subsequence. -/
theorem joint_actual_factorial_subsequence (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (tp : ∀ n, 0 < t n) (grow : Tendsto t atTop atTop)
    (w : ℕ → ℕ → ℝ)
    (wp : ∀ n, ∀ p ∈ jointActualPrimeBand c 1 (t n), 0 ≤ w n p ∧ w n p ≤ 1)
    (d : ℕ → ℝ) (dp : ∀ n, d n ∈ Set.Icc (0:ℝ) 1) :
    ∃ (ν : FiniteMeasure (JointActualRectangle c)) (φ : ℕ → ℕ) (d₀ : ℝ),
      StrictMono φ ∧ d₀ ∈ Set.Icc (0:ℝ) 1 ∧ Tendsto (d ∘ φ) atTop (𝓝 d₀) ∧
      Tendsto (fun n => jointActualMarkedIntensity c (t (φ n)) (tp (φ n))
        (w (φ n)) (wp (φ n))) atTop (𝓝 ν) ∧
      ν.toMeasure.map (fun z : JointActualRectangle c => (z.1:ℝ)) =
        jointActualLocationIntensity c ∧
      (∃ κ : ProbabilityTheory.Kernel (Set.Icc c 1) (Set.Icc (0:ℝ) 1),
        ProbabilityTheory.IsMarkovKernel κ ∧ ν.toMeasure.fst.compProd κ = ν.toMeasure) ∧
      (∀ j, Tendsto (fun n => jointActualFactorialIntensity c (t (φ n)) (tp (φ n))
        (w (φ n)) (wp (φ n)) j) atTop (𝓝 (jointActualFactorialLimit c j ν))) ∧
      Tendsto (fun n => ∑ D ∈ (jointActualPrimeBand c 1 (t (φ n))).powerset.filter
          (fun D => D.prod id ≤ ⌊exp (t (φ n))⌋₊),
        maskDelta (fun B => max (B.sum (w (φ n))-d (φ n)-1) 0) D / ((D.prod id:ℕ):ℝ)) atTop
        (𝓝 (∑ j ∈ range (⌊1/c⌋₊+1),
          (∫ z, jointActualDeltaPrice c j d₀ z ∂(jointActualFactorialLimit c j ν).toMeasure) /
            (j.factorial:ℝ))) := by
  obtain ⟨ν,φ,mono,conv,marginal,kernel,_⟩ :=
    joint_actual_marked_subsequence_with_projection c cp cu t tp grow w wp
  obtain ⟨d₀,hd₀,ψ,increasing,dc⟩ := isCompact_Icc.tendsto_subseq (fun n => dp (φ n))
  have compmono : StrictMono (φ ∘ ψ) := mono.comp increasing
  have grow' := grow.comp compmono.tendsto_atTop
  have conv' := conv.comp increasing.tendsto_atTop
  refine ⟨ν,φ ∘ ψ,d₀,compmono,hd₀,dc,conv',marginal,kernel,?_,?_⟩
  · intro j
    exact joint_actual_factorial_weak_convergence c cp cu (t ∘ (φ ∘ ψ))
      (fun n => tp (φ (ψ n))) grow' (fun n => w (φ (ψ n)))
      (fun n => wp (φ (ψ n))) ν conv' j
  · exact joint_actual_inverse_hinge_limit c cp cu (t ∘ (φ ∘ ψ))
      (fun n => tp (φ (ψ n))) grow' (fun n => w (φ (ψ n)))
      (fun n => wp (φ (ψ n))) ν conv' (d ∘ (φ ∘ ψ)) d₀ dc

end
end Erdos708
