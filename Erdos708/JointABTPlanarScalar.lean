import Erdos708.JointABTSharedStrata
import Erdos708.JointABTMarkedWindowHinge
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

namespace Erdos708
open MeasureTheory ProbabilityTheory Finset Set Real Filter
open scoped ENNReal
noncomputable section

def jointABTPlanarGap (i : ℤ) (q : JointABTPlanarConfiguration) :=
  jointABTPlanarX (i+1) q-jointABTPlanarX i q

theorem joint_abt_planar_gap_measurable (i : ℤ) : Measurable (jointABTPlanarGap i) :=
  (joint_abt_planar_X_measurable (i+1)).sub (joint_abt_planar_X_measurable i)

def jointABTPlanarCommon (c : ℝ) (i : ℤ) (q : JointABTPlanarConfiguration) : Prop :=
  jointABTPlanarGap i q ∈ Icc c 1 ∧ jointABTPlanarX (i+1) q < 1

def jointABTPlanarExtra (c : ℝ) (i : ℤ) (q : JointABTPlanarConfiguration) : Prop :=
  jointABTPlanarGap i q ∈ Icc c 1 ∧ 1 ≤ jointABTPlanarX (i+1) q

theorem joint_abt_planar_common_measurable (c : ℝ) (i : ℤ) :
    MeasurableSet {q | jointABTPlanarCommon c i q} :=
  (measurableSet_Icc.preimage (joint_abt_planar_gap_measurable i)).inter
    (measurableSet_lt (joint_abt_planar_X_measurable (i+1)) measurable_const)

theorem joint_abt_planar_extra_measurable (c : ℝ) (i : ℤ) :
    MeasurableSet {q | jointABTPlanarExtra c i q} :=
  (measurableSet_Icc.preimage (joint_abt_planar_gap_measurable i)).inter
    (measurableSet_le measurable_const (joint_abt_planar_X_measurable (i+1)))

/-- The subprobability on one exact finite stratum of the actual
planar sample. Common/extra predicates depend measurably on the
upper endpoint, without first choosing a measurable global cut. -/
def jointABTPlanarStratum (c : ℝ) (s : JointABTSharedStratum) : Set JointABTPlanarConfiguration :=
  jointABTSharedStratumSet (jointABTPlanarCommon c) (jointABTPlanarExtra c) jointABTCutEvent s

def jointABTPlanarStratumLaw (c : ℝ) (s : JointABTSharedStratum) : Measure JointABTPlanarConfiguration :=
  jointABTPlanarLaw.restrict (jointABTPlanarStratum c s)

theorem joint_abt_planar_stratum_measurable (c : ℝ) (s : JointABTSharedStratum) :
    MeasurableSet (jointABTPlanarStratum c s) :=
  joint_abt_shared_stratum_measurable _ _ _ (joint_abt_planar_common_measurable c)
    (joint_abt_planar_extra_measurable c) joint_abt_cut_event_measurable s

theorem joint_abt_planar_stratum_good
    (c : ℝ) {q : JointABTPlanarConfiguration}
    (finite : {i : ℤ | jointABTPlanarGap i q ∈ Icc c 1}.Finite)
    (cut : ∃! k : ℤ, jointABTCutEvent k q) :
    ∃ s, q ∈ jointABTPlanarStratum c s := by
  classical
  have C : {i : ℤ | jointABTPlanarCommon c i q}.Finite := finite.subset (fun i h => h.1)
  have E : {i : ℤ | jointABTPlanarExtra c i q}.Finite := finite.subset (fun i h => h.1)
  obtain ⟨k,hk,unique⟩ := cut
  refine ⟨(C.toFinset,E.toFinset,k),?_,?_,?_⟩
  · intro i; exact (Set.Finite.mem_toFinset C).symm
  · intro i; exact (Set.Finite.mem_toFinset E).symm
  · intro i; exact ⟨unique i,fun eq => eq.symm ▸ hk⟩

theorem joint_abt_planar_stratum_partition
    (c : ℝ) (good : ∀ᵐ q ∂jointABTPlanarLaw,
      {i : ℤ | jointABTPlanarGap i q ∈ Icc c 1}.Finite ∧ ∃! k : ℤ, jointABTCutEvent k q) :
    Measure.sum (jointABTPlanarStratumLaw c)=jointABTPlanarLaw ∧
      (∑' s, jointABTPlanarStratumLaw c s Set.univ)=1 := by
  have exact' := joint_abt_shared_strata_measure_sum jointABTPlanarLaw _ _ _
    (joint_abt_planar_common_measurable c) (joint_abt_planar_extra_measurable c)
    joint_abt_cut_event_measurable
    (good.mono (fun _ h => joint_abt_planar_stratum_good c h.1 h.2))
  refine ⟨exact',?_⟩
  rw [← Measure.sum_apply _ MeasurableSet.univ]
  rw [show Measure.sum (jointABTPlanarStratumLaw c)=jointABTPlanarLaw from exact',measure_univ]

/-- Fixed labels of the full y-window in a stratum, and the same labels
embedded into the chart with one additional, never-shared terminal slot. -/
def jointABTPlanarBandLabels (s : JointABTSharedStratum) : Finset ℤ := s.1 ∪ s.2.1

def jointABTPlanarBandEnum (s : JointABTSharedStratum) :
    Fin (jointABTPlanarBandLabels s).card ≃ (jointABTPlanarBandLabels s : Type) :=
  Fintype.equivOfCardEq (by simp)

def jointABTPlanarCommonSlots (s : JointABTSharedStratum) :
    Finset (Fin ((jointABTPlanarBandLabels s).card+1)) :=
  ((Finset.univ : Finset (Fin (jointABTPlanarBandLabels s).card)).filter
    (fun i => (jointABTPlanarBandEnum s i : ℤ) ∈ s.1)).map Fin.castSuccEmb

def jointABTPlanarExtraSlots (s : JointABTSharedStratum) :
    Finset (Fin ((jointABTPlanarBandLabels s).card+1)) :=
  ((Finset.univ : Finset (Fin (jointABTPlanarBandLabels s).card)).filter
    (fun i => (jointABTPlanarBandEnum s i : ℤ) ∈ s.2.1 ∧
      (jointABTPlanarBandEnum s i : ℤ) ∉ s.1)).map Fin.castSuccEmb

theorem joint_abt_planar_stratum_full_labels (c : ℝ) (s : JointABTSharedStratum)
    {q : JointABTPlanarConfiguration} (hq : q ∈ jointABTPlanarStratum c s) (i : ℤ) :
    i∈jointABTPlanarBandLabels s ↔ jointABTPlanarGap i q∈Icc c 1 := by
  rw [jointABTPlanarBandLabels,Finset.mem_union,← hq.1 i,← hq.2.1 i]
  unfold jointABTPlanarCommon jointABTPlanarExtra
  exact ⟨fun h => h.elim And.left And.left,fun hy =>
    (lt_or_ge (jointABTPlanarX (i+1) q) 1).elim (fun ha => Or.inl ⟨hy,ha⟩)
      (fun hb => Or.inr ⟨hy,hb⟩)⟩

theorem joint_abt_planar_stratum_slot_partition (s : JointABTSharedStratum) :
    (Finset.univ : Finset (Fin (jointABTPlanarBandLabels s).card)).image Fin.castSucc =
      jointABTPlanarCommonSlots s ∪ jointABTPlanarExtraSlots s := by
  classical
  ext i
  simp only [jointABTPlanarCommonSlots,jointABTPlanarExtraSlots,Finset.mem_union,Finset.mem_map,
    Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_filter,Fin.castSuccEmb_apply]
  constructor
  · rintro ⟨j,rfl⟩
    have h := (jointABTPlanarBandEnum s j).2
    by_cases C : (jointABTPlanarBandEnum s j : ℤ) ∈ s.1
    · exact Or.inl ⟨j,C,rfl⟩
    · exact Or.inr ⟨j,⟨(Finset.mem_union.mp h).resolve_left C,C⟩,rfl⟩
  · rintro (⟨j,_,rfl⟩|⟨j,_,rfl⟩) <;> exact ⟨j,rfl⟩

theorem joint_abt_planar_stratum_slot_disjoint (s : JointABTSharedStratum) :
    Disjoint (jointABTPlanarCommonSlots s) (jointABTPlanarExtraSlots s) := by
  refine Finset.disjoint_left.mpr ?_
  intro i hi he
  obtain ⟨j,hj,hij⟩ := Finset.mem_map.mp hi
  obtain ⟨k,hk,hik⟩ := Finset.mem_map.mp he
  have jk := Fin.castSucc_injective _ (hij.trans hik.symm)
  subst k
  exact (Finset.mem_filter.mp hk).2.2 (Finset.mem_filter.mp hj).2

/-- Location for one finite mark slot. Only the terminal uses 1-X_k;
common and extra coordinates use the actual gap exactly on the stratum. -/
def jointABTPlanarSlotLocation (c : ℝ) (cu : c≤1) (s : JointABTSharedStratum)
    (i : Fin ((jointABTPlanarBandLabels s).card+1)) (q : JointABTPlanarConfiguration) :
    Icc c 1 :=
  projIcc c 1 cu (Fin.lastCases (1-jointABTPlanarX s.2.2 q)
    (fun j => jointABTPlanarGap (jointABTPlanarBandEnum s j) q) i)

theorem joint_abt_planar_slot_location_measurable (c : ℝ) (cu : c≤1) (s : JointABTSharedStratum)
    (i : Fin ((jointABTPlanarBandLabels s).card+1)) :
    Measurable (jointABTPlanarSlotLocation c cu s i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have eq : jointABTPlanarSlotLocation c cu s (Fin.last _) =
        (projIcc c 1 cu) ∘ (fun q => 1-jointABTPlanarX s.2.2 q) := by
      funext q; simp only [jointABTPlanarSlotLocation,Fin.lastCases_last,Function.comp_apply]
    rw [eq]
    exact continuous_projIcc.measurable.comp
      ((measurable_const (a := (1:ℝ))).sub (joint_abt_planar_X_measurable s.2.2))
  · have eq : jointABTPlanarSlotLocation c cu s j.castSucc =
        (projIcc c 1 cu) ∘ jointABTPlanarGap (jointABTPlanarBandEnum s j) := by
      funext q; simp only [jointABTPlanarSlotLocation,Fin.lastCases_castSucc,Function.comp_apply]
    rw [eq]
    exact continuous_projIcc.measurable.comp
      (joint_abt_planar_gap_measurable (jointABTPlanarBandEnum s j))

theorem joint_abt_planar_slot_selected_location (c : ℝ) (cu : c≤1) (s : JointABTSharedStratum)
    (q : JointABTPlanarConfiguration) (hq : q∈jointABTPlanarStratum c s)
    (i : Fin (jointABTPlanarBandLabels s).card) :
    (jointABTPlanarSlotLocation c cu s i.castSucc q:ℝ) =
      jointABTPlanarGap (jointABTPlanarBandEnum s i) q := by
  unfold jointABTPlanarSlotLocation
  rw [Fin.lastCases_castSucc,projIcc_of_mem]
  exact (joint_abt_planar_stratum_full_labels c s hq _).mp (jointABTPlanarBandEnum s i).2

theorem joint_abt_planar_slot_terminal_location (c : ℝ) (cu : c≤1) (s : JointABTSharedStratum)
    (q : JointABTPlanarConfiguration) (active : 1-jointABTPlanarX s.2.2 q∈Icc c 1) :
    (jointABTPlanarSlotLocation c cu s (Fin.last _) q:ℝ) = 1-jointABTPlanarX s.2.2 q := by
  unfold jointABTPlanarSlotLocation
  rw [Fin.lastCases_last,projIcc_of_mem cu active]

/-- Conditional marking commutes with a choice of distinct slots. The
other marks on the same realization (including terminal marks) do not
alter the selected load law. -/
theorem joint_abt_selected_mark_load_test {Ω L B : Type*}
    [MeasurableSpace Ω] [MeasurableSpace L] [MeasurableSpace B] [Nonempty B]
    (μ : Measure Ω) [SFinite μ] (κ : Kernel L B) [IsMarkovKernel κ]
    (m n : ℕ) (loc : Fin m → Ω → L) (lm : ∀ i, Measurable (loc i))
    (pick : Fin n → Fin m) (inj : Function.Injective pick)
    (w : L × B → ℝ) (wm : Measurable w) (F : ℝ → ENNReal) (Fm : Measurable F) :
    let K := jointFiniteMarkKernel m (fun i => κ.comap (loc i) (lm i))
    let J := jointFiniteMarkKernel n (fun i => κ.comap (loc (pick i)) (lm (pick i)))
    (∫⁻ a : Ω × (Fin m → B), F (∑ i, w (loc (pick i) a.1,a.2 (pick i))) ∂μ.compProd K) =
      ∫⁻ ω, ∫⁻ y : Fin n → B, F (∑ i, w (loc (pick i) ω,y i)) ∂J ω ∂μ := by
  intro K J
  have Gm : Measurable (fun a : Ω × (Fin m → B) =>
    F (∑ i, w (loc (pick i) a.1,a.2 (pick i)))) :=
    Fm.comp (Finset.measurable_sum _ fun i _ =>
      wm.comp (((lm (pick i)).comp measurable_fst).prodMk ((measurable_pi_apply (pick i)).comp measurable_snd)))
  rw [Measure.lintegral_compProd Gm]
  apply lintegral_congr
  intro ω
  let G (y : Fin n → B) := F (∑ i, w (loc (pick i) ω,y i))
  have g : Measurable G := Fm.comp (Finset.measurable_sum _ fun i _ =>
    wm.comp (measurable_const.prodMk (measurable_pi_apply i)))
  have pm : Measurable (fun y : Fin m → B => fun i : Fin n => y (pick i)) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (pick i))
  have eq : (K ω).map (fun y : Fin m → B => fun i : Fin n => y (pick i)) = J ω := by
    change (jointFiniteMarkKernel m (fun i => κ.comap (loc i) (lm i)) ω).map _ =
      jointFiniteMarkKernel n (fun i => κ.comap (loc (pick i)) (lm (pick i))) ω
    simp only [joint_finite_mark_kernel_apply,Kernel.comap_apply]
    exact joint_finite_mark_injective_marginal (fun i => κ (loc i ω)) pick inj
  change (∫⁻ y, G (fun i => y (pick i)) ∂K ω) = ∫⁻ y, G y ∂J ω
  rw [← lintegral_map g pm,eq]

/-- A symmetric nonnegative marked test attached to a counted location chart.
This works for any ordering and therefore applies to a y-band enumerated
in original cumulative-X order. -/
def jointABTChartConditionalMarkTest {L B : Type*}
    [MeasurableSpace L] [MeasurableSpace B] [Nonempty B]
    (κ : Kernel L B) (w : L × B → ℝ) (F : ℝ → ENNReal)
    (x : ABTChart L) : ENNReal :=
  let n := x.1
  let K := jointFiniteMarkKernel n (fun i => κ.comap
    (fun a : Fin n → L => a i) (measurable_pi_apply i))
  ∫⁻ y, F (∑ i, w (x.2 i,y i)) ∂K x.2

theorem joint_abt_chart_conditional_mark_test_measurable {L B : Type*}
    [MeasurableSpace L] [MeasurableSpace B] [Nonempty B]
    (κ : Kernel L B) [IsMarkovKernel κ] (w : L × B → ℝ) (wm : Measurable w)
    (F : ℝ → ENNReal) (Fm : Measurable F) :
    Measurable (jointABTChartConditionalMarkTest κ w F) := by
  intro s sm
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  let G (x : (Fin n → L) × (Fin n → B)) : ENNReal := F (∑ i, w (x.1 i,x.2 i))
  have Gm : Measurable G := Fm.comp (Finset.measurable_sum _ fun i _ =>
    wm.comp (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)))
  exact (Measurable.lintegral_kernel_prod_right'
    (κ := jointFiniteMarkKernel n (fun i => κ.comap (fun a : Fin n → L => a i) (measurable_pi_apply i))) Gm) sm

theorem joint_abt_chart_conditional_mark_test_symmetric {L B : Type*}
    [MeasurableSpace L] [MeasurableSpace B] [Nonempty B]
    (κ : Kernel L B) [IsMarkovKernel κ] (w : L × B → ℝ) (wm : Measurable w)
    (F : ℝ → ENNReal) (Fm : Measurable F) (n : ℕ)
    (x : Fin n → L) (e : Equiv.Perm (Fin n)) :
    jointABTChartConditionalMarkTest κ w F ⟨n,x ∘ e⟩ =
      jointABTChartConditionalMarkTest κ w F ⟨n,x⟩ := by
  unfold jointABTChartConditionalMarkTest
  simp only [joint_finite_mark_kernel_apply,Kernel.comap_apply,Function.comp_apply]
  have sm (v : Fin n → L) : Measurable (fun y : Fin n → B => ∑ i, w (v i,y i)) :=
    Finset.measurable_sum _ fun i _ => wm.comp (measurable_const.prodMk (measurable_pi_apply i))
  calc
    _ = ∫⁻ s, F s ∂(Measure.pi (fun i => κ (x (e i)))).map
        (fun a : Fin n → B => ∑ i, w (x (e i),a i)) := (lintegral_map Fm (sm (x ∘ e))).symm
    _ = ∫⁻ s, F s ∂(Measure.pi (fun i => κ (x i))).map
        (fun a : Fin n → B => ∑ i, w (x i,a i)) := by
      rw [joint_abt_marked_tuple_load_perm κ w wm n x e]
    _ = _ := lintegral_map Fm (sm x)

theorem joint_abt_iid_chart_conditional_mark_test {L B : Type*}
    [MeasurableSpace L] [MeasurableSpace B] [Nonempty B]
    (r : NNReal) (p : Measure L) [IsProbabilityMeasure p]
    (κ : Kernel L B) [IsMarkovKernel κ]
    (ν : FiniteMeasure (L × B)) (vn : ν.toMeasure=(r:ENNReal) • p.compProd κ)
    (w : L × B → ℝ) (wm : Measurable w) (F : ℝ → ENNReal) (Fm : Measurable F) :
    (∫⁻ x, jointABTChartConditionalMarkTest κ w F x ∂abtFinitePoissonChart r p) =
      ∫⁻ u, F u ∂jointMarkedPoissonLoad ν w := by
  classical
  rw [abtFinitePoissonChart,jointMarkedPoissonLoad,lintegral_sum_measure,lintegral_sum_measure]
  apply tsum_congr
  intro n
  let K := jointFiniteMarkKernel n (fun i => κ.comap (fun x : Fin n → L => x i) (measurable_pi_apply i))
  let join := fun a : (Fin n → L) × (Fin n → B) => fun i => (a.1 i,a.2 i)
  let load := fun y : Fin n → L × B => ∑ i, w (y i)
  have jm : Measurable join := measurable_pi_iff.mpr (fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have lm : Measurable load := Finset.measurable_sum _ fun i _ =>
    wm.comp (measurable_pi_apply i)
  rw [← joint_abt_marked_poisson_layer r (p.compProd κ) ν vn w n,
    lintegral_smul_measure,lintegral_smul_measure,
    lintegral_map (joint_abt_chart_conditional_mark_test_measurable κ w wm F Fm) (abt_chart_mk_measurable n),
    lintegral_map Fm lm]
  congr 1
  rw [← joint_finite_mark_product_compProd n p κ]
  change _ = ∫⁻ x, F (load x) ∂((Measure.pi (fun _ : Fin n => p)).compProd K).map join
  have h := lintegral_map (μ := (Measure.pi (fun _ : Fin n => p)).compProd K)
    (Fm.comp lm) jm
  change (∫⁻ x, F (load x) ∂((Measure.pi (fun _ : Fin n => p)).compProd K).map join) =
    ∫⁻ x, F (load (join x)) ∂(Measure.pi (fun _ : Fin n => p)).compProd K at h
  rw [h]
  exact (Measure.lintegral_compProd (μ := Measure.pi (fun _ : Fin n => p))
    (κ := K) ((Fm.comp lm).comp jm)).symm

/-- The selected marks of an actual shared realization have the same
hinge as the finite Poisson chart when its unmarked band agrees on
symmetric tests. The selected slots may be ordered in any way, and may
share the same marks with a different (canonical) chart. -/
theorem joint_abt_selected_mark_hinge_from_symmetric_chart
    {ι L B : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    [MeasurableSpace L] [MeasurableSpace B] [Nonempty B]
    (μ : ∀ i, Measure (Ω i)) [∀ i, SFinite (μ i)]
    (κ : Kernel L B) [IsMarkovKernel κ]
    (m n : ι → ℕ) (loc : ∀ i, Fin (m i) → Ω i → L)
    (lm : ∀ i j, Measurable (loc i j))
    (pick : ∀ i, Fin (n i) → Fin (m i)) (inj : ∀ i, Function.Injective (pick i))
    (r : NNReal) (p : Measure L) [IsProbabilityMeasure p]
    (ν : FiniteMeasure (L × B)) (vn : ν.toMeasure=(r:ENNReal) • p.compProd κ)
    (w : L × B → ℝ) (wm : Measurable w) (wp : ∀ z, 0≤w z ∧ w z≤1)
    (d : ℝ) (dp : 0≤d)
    (agree : ∀ g : ABTChart L → ENNReal, Measurable g →
      (∀ (k : ℕ) (x : Fin k → L) (e : Equiv.Perm (Fin k)), g ⟨k,x ∘ e⟩=g ⟨k,x⟩) →
      (∑' i, ∫⁻ ω, g ⟨n i,fun j => loc i (pick i j) ω⟩ ∂μ i) =
        ∫⁻ x, g x ∂abtFinitePoissonChart r p) :
    let K := fun i => jointFiniteMarkKernel (m i) (fun j => κ.comap (loc i j) (lm i j))
    let F := fun u : ℝ => ENNReal.ofReal (max (u-d) 0)
    (∑' i, ∫⁻ a : Ω i × (Fin (m i) → B),
      F (∑ j, w (loc i (pick i j) a.1,a.2 (pick i j))) ∂(μ i).compProd (K i)) =
        ENNReal.ofReal (jointMarkedPoissonHinge ν w d) := by
  intro K F
  have fc : Continuous (fun u : ℝ => max (u-d) 0) := by fun_prop
  have Fm : Measurable F := fc.measurable.ennreal_ofReal
  let g := jointABTChartConditionalMarkTest κ w F
  have gm := joint_abt_chart_conditional_mark_test_measurable κ w wm F Fm
  have gs := joint_abt_chart_conditional_mark_test_symmetric κ w wm F Fm
  have band := agree g gm gs
  have mark (i : ι) :
      (∫⁻ a : Ω i × (Fin (m i) → B),
        F (∑ j, w (loc i (pick i j) a.1,a.2 (pick i j))) ∂(μ i).compProd (K i)) =
      ∫⁻ ω, g ⟨n i,fun j => loc i (pick i j) ω⟩ ∂μ i := by
    have result := joint_abt_selected_mark_load_test (μ i) κ (m i) (n i) (loc i)
      (lm i) (pick i) (inj i) w wm F Fm
    refine result.trans ?_
    apply lintegral_congr
    intro ω
    have h := joint_finite_mark_kernel_apply (n i)
      (fun j => κ.comap (loc i (pick i j)) (lm i (pick i j))) ω
    change (∫⁻ y : Fin (n i) → B, F (∑ j,w (loc i (pick i j) ω,y j)) ∂
      jointFiniteMarkKernel (n i) (fun j => κ.comap (loc i (pick i j)) (lm i (pick i j))) ω) =
      g ⟨n i,fun j => loc i (pick i j) ω⟩
    rw [h]
    unfold g jointABTChartConditionalMarkTest
    simp only [joint_finite_mark_kernel_apply,Kernel.comap_apply]
  rw [tsum_congr mark,band,joint_abt_iid_chart_conditional_mark_test r p κ ν vn w wm F Fm]
  have exp := (joint_marked_poisson_exponential ν w wm wp 1).1
  simp only [one_mul] at exp
  have hi : Integrable (fun y : ℝ => max (y-d) 0) (jointMarkedPoissonLoad ν w) := by
    apply exp.mono' fc.aestronglyMeasurable
    filter_upwards [joint_marked_poisson_nonnegative ν w wm (fun x => (wp x).1)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact (max_le (sub_le_self _ dp) hy).trans (by linarith [Real.add_one_le_exp y])
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => le_max_right _ _),
    joint_marked_poisson_hinge_eq ν w wm wp d dp]

/-- Package the common, extra and fresh terminal prices from one marked
chart per stratum as a single probability law. The exact y-window
symmetric test establishes the real independent hinge expectation. -/
theorem joint_abt_shared_scalar_law_from_symmetric_chart
    {ι L B : Type*} [Countable ι] {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    [MeasurableSpace L] [MeasurableSpace B] [Nonempty B]
    (μ : ∀ i, Measure (Ω i)) [∀ i, SFinite (μ i)]
    (κ : Kernel L B) [IsMarkovKernel κ]
    (m n : ι → ℕ) (loc : ∀ i, Fin (m i) → Ω i → L)
    (lm : ∀ i j, Measurable (loc i j))
    (pick : ∀ i, Fin (n i) → Fin (m i)) (inj : ∀ i, Function.Injective (pick i))
    (common extra : ∀ i, Finset (Fin (m i)))
    (dis : ∀ i, Disjoint (common i) (extra i))
    (parts : ∀ i, (Finset.univ : Finset (Fin (n i))).image (pick i) = common i ∪ extra i)
    (terminal : ∀ i, Fin (m i)) (active : ∀ i, Set (Ω i))
    (am : ∀ i, MeasurableSet (active i))
    (total : (∑' i, μ i Set.univ)=1)
    (r : NNReal) (p : Measure L) [IsProbabilityMeasure p]
    (ν : FiniteMeasure (L × B)) (vn : ν.toMeasure=(r:ENNReal) • p.compProd κ)
    (w : L × B → ℝ) (wm : Measurable w) (wp : ∀ z, 0≤w z ∧ w z≤1)
    (d : ℝ) (dp : 0≤d)
    (agree : ∀ g : ABTChart L → ENNReal, Measurable g →
      (∀ (k : ℕ) (x : Fin k → L) (e : Equiv.Perm (Fin k)), g ⟨k,x ∘ e⟩=g ⟨k,x⟩) →
      (∑' i, ∫⁻ ω, g ⟨n i,fun j => loc i (pick i j) ω⟩ ∂μ i) =
        ∫⁻ x, g x ∂abtFinitePoissonChart r p) :
    let K := fun i => jointFiniteMarkKernel (m i) (fun j => κ.comap (loc i j) (lm i j))
    let price := fun (i : ι) (j : Fin (m i)) (a : Ω i × (Fin (m i) → B)) =>
      w (loc i j a.1,a.2 j)
    let commonLoad := fun (i : ι) (a : Ω i × (Fin (m i) → B)) => ∑ j ∈ common i, price i j a
    let extraLoad := fun (i : ι) (a : Ω i × (Fin (m i) → B)) => ∑ j ∈ extra i, price i j a
    let endLoad := fun (i : ι) (a : Ω i × (Fin (m i) → B)) => by
      classical exact if a.1 ∈ active i then price i (terminal i) a else 0
    let G := fun (i : ι) (a : Ω i × (Fin (m i) → B)) => (commonLoad i a,extraLoad i a,endLoad i a)
    let ρ := Measure.sum (fun i => ((μ i).compProd (K i)).map (G i))
    IsProbabilityMeasure ρ ∧
      (∀ᵐ a ∂ρ, 0 ≤ a.2.1 ∧ a.2.2 ≤ 1) ∧
      Integrable (fun a : ℝ × ℝ × ℝ => max (a.1+a.2.2-d-1) 0) ρ ∧
      Integrable (fun a : ℝ × ℝ × ℝ => max (a.1+a.2.1-d) 0) ρ ∧
      (∫ a : ℝ × ℝ × ℝ, max (a.1+a.2.1-d) 0 ∂ρ) = jointMarkedPoissonHinge ν w d ∧
      (∫ a : ℝ × ℝ × ℝ, max (a.1+a.2.2-d-1) 0 ∂ρ) =
        ∑' i, ∫ a, max (commonLoad i a+endLoad i a-d-1) 0 ∂(μ i).compProd (K i) := by
  classical
  intro K price C E J G ρ
  have pm (i : ι) (j : Fin (m i)) : Measurable (price i j) :=
    wm.comp (((lm i j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd))
  have cm (i : ι) : Measurable (C i) := Finset.measurable_sum _ fun j _ => pm i j
  have em (i : ι) : Measurable (E i) := Finset.measurable_sum _ fun j _ => pm i j
  have jm (i : ι) : Measurable (J i) := Measurable.ite ((am i).preimage measurable_fst) (pm i (terminal i)) measurable_const
  have gm (i : ι) : Measurable (G i) := (cm i).prodMk ((em i).prodMk (jm i))
  have mado (i : ι) (a : Ω i × (Fin (m i) → B)) : 0≤E i a ∧ J i a≤1 := by
    refine ⟨sum_nonneg (fun _ _ => (wp _).1),?_⟩
    dsimp [J]
    split_ifs
    · exact (wp _).2
    · norm_num
  have prob : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    change (Measure.sum (fun i => ((μ i).compProd (K i)).map (G i))) Set.univ=1
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [Measure.map_apply (gm _) MeasurableSet.univ,Set.preimage_univ]
    rw [← total]
    apply tsum_congr
    intro i
    rw [Measure.compProd_apply MeasurableSet.univ]
    simp only [Set.preimage_univ,measure_univ,lintegral_one]
  have bd : ∀ᵐ a ∂ρ, 0≤a.2.1 ∧ a.2.2≤1 := by
    apply Measure.ae_sum_iff.mpr
    intro i
    refine (ae_map_iff (gm i).aemeasurable ?_).mpr (ae_of_all _ (mado i))
    exact (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le (measurable_snd.comp measurable_snd) measurable_const)
  let f (a : ℝ × ℝ × ℝ) := max (a.1+a.2.2-d-1) 0
  let g (a : ℝ × ℝ × ℝ) := max (a.1+a.2.1-d) 0
  have fm : Measurable f := by dsimp [f]; fun_prop
  have g'm : Measurable g := by dsimp [g]; fun_prop
  have eF : (∫⁻ a, ENNReal.ofReal (g a) ∂ρ) =
      ENNReal.ofReal (jointMarkedPoissonHinge ν w d) := by
    change (∫⁻ a, ENNReal.ofReal (g a) ∂Measure.sum
      (fun i => ((μ i).compProd (K i)).map (G i))) = _
    rw [lintegral_sum_measure]
    refine Eq.trans (tsum_congr (fun i => ?_))
      (joint_abt_selected_mark_hinge_from_symmetric_chart μ κ m n loc lm pick inj
        r p ν vn w wm wp d dp agree)
    rw [lintegral_map g'm.ennreal_ofReal (gm i)]
    apply lintegral_congr
    intro a
    change ENNReal.ofReal (max (C i a+E i a-d) 0) =
      ENNReal.ofReal (max ((∑ j, price i (pick i j) a)-d) 0)
    have ce : C i a+E i a = ∑ j, price i (pick i j) a := by
      change (∑ j ∈ common i, price i j a)+(∑ j ∈ extra i, price i j a) =
        ∑ j : Fin (n i), price i (pick i j) a
      calc
        _ = ∑ j ∈ common i ∪ extra i, price i j a := (sum_union (dis i)).symm
        _ = _ := by rw [← parts i,sum_image (inj i).injOn]
    rw [ce]
  have gi : Integrable g ρ := by
    refine ⟨g'm.aestronglyMeasurable,?_⟩
    have H : (∫⁻ a, ‖g a‖ₑ ∂ρ) = ∫⁻ a, ENNReal.ofReal (g a) ∂ρ := by
      apply lintegral_congr
      intro a
      rw [← ofReal_norm,Real.norm_of_nonneg (le_max_right _ _)]
    rw [hasFiniteIntegral_iff_enorm,H,eF]
    exact ENNReal.ofReal_lt_top
  have fi : Integrable f ρ := by
    apply gi.mono' fm.aestronglyMeasurable
    filter_upwards [bd] with a ha
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le_max (by linarith only [ha.1,ha.2]) le_rfl
  have eq := ofReal_integral_eq_lintegral_ofReal gi (ae_of_all _ fun _ => le_max_right _ _)
  rw [eF] at eq
  have gr : 0≤∫ a, g a ∂ρ := integral_nonneg (fun _ => le_max_right _ _)
  have exr : 0≤jointMarkedPoissonHinge ν w d := by
    rw [← joint_marked_poisson_hinge_eq ν w wm wp d dp]
    exact integral_nonneg (fun _ => le_max_right _ _)
  refine ⟨prob,bd,fi,gi,(ENNReal.ofReal_eq_ofReal_iff gr exr).mp eq,?_⟩
  change (∫ a, f a ∂Measure.sum (fun i => ((μ i).compProd (K i)).map (G i))) = _
  rw [integral_sum_measure fi]
  apply tsum_congr
  intro i
  exact integral_map (gm i).aemeasurable fm.aestronglyMeasurable

/-- The actual scalar law obtained by assigning a common mark once and
adding one fresh mark for the terminal slot at every planar stratum. -/
def jointABTPlanarScalarLaw (c : ℝ) (cu : c≤1)
    (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1)) : Measure (ℝ × ℝ × ℝ) :=
  Measure.sum (fun s : JointABTSharedStratum =>
    let K := jointFiniteMarkKernel ((jointABTPlanarBandLabels s).card+1)
      (fun j => κ.comap (jointABTPlanarSlotLocation c cu s j)
        (joint_abt_planar_slot_location_measurable c cu s j))
    let price (j : Fin ((jointABTPlanarBandLabels s).card+1))
        (a : JointABTPlanarConfiguration × (Fin ((jointABTPlanarBandLabels s).card+1) → Icc (0:ℝ) 1)) :=
      (a.2 j:ℝ)
    let C a := ∑ j ∈ jointABTPlanarCommonSlots s, price j a
    let E a := ∑ j ∈ jointABTPlanarExtraSlots s, price j a
    let J a := if 1-jointABTPlanarX s.2.2 a.1∈Icc c 1 then price (Fin.last _) a else 0
    ((jointABTPlanarStratumLaw c s).compProd K).map (fun a => (C a,E a,J a)))

/-- Actual y-window equality is needed only for symmetric, measurable
tests. No independence of the ordered y points is assumed. The real
canonical-side identity refers to exactly the same common price variables. -/
theorem joint_abt_planar_scalar_witness (c : ℝ) (cp : 0<c) (cu : c<1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (proj : ν.toMeasure.map (fun x : JointActualRectangle c => (x.1:ℝ)) =
      jointActualLocationIntensity c)
    (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (ker : ν.toMeasure.fst.compProd κ=ν.toMeasure)
    (good : ∀ᵐ q ∂jointABTPlanarLaw,
      {i : ℤ | jointABTPlanarGap i q ∈ Icc c 1}.Finite ∧ ∃! k : ℤ, jointABTCutEvent k q)
    (d : ℝ) (dp : 0≤d)
    (agree :
      let r : NNReal := ⟨log (1/c), (log_pos ((one_lt_div cp).mpr (by simpa using cu))).le⟩
      let p : Measure (Icc c 1) := (r:ENNReal)⁻¹ • ν.toMeasure.fst
      ∀ g : ABTChart (Icc c 1) → ENNReal, Measurable g →
      (∀ (k : ℕ) (x : Fin k → Icc c 1) (e : Equiv.Perm (Fin k)), g ⟨k,x ∘ e⟩=g ⟨k,x⟩) →
      (∑' s : JointABTSharedStratum, ∫⁻ q, g ⟨(jointABTPlanarBandLabels s).card,
        fun j => jointABTPlanarSlotLocation c cu.le s j.castSucc q⟩ ∂jointABTPlanarStratumLaw c s) =
        ∫⁻ x, g x ∂abtFinitePoissonChart r p) :
    let ρ := jointABTPlanarScalarLaw c cu.le κ
    let K := fun s : JointABTSharedStratum => jointFiniteMarkKernel
      ((jointABTPlanarBandLabels s).card+1)
      (fun j => κ.comap (jointABTPlanarSlotLocation c cu.le s j)
        (joint_abt_planar_slot_location_measurable c cu.le s j))
    let canonical := fun s : JointABTSharedStratum =>
      fun a : JointABTPlanarConfiguration × (Fin ((jointABTPlanarBandLabels s).card+1) → Icc (0:ℝ) 1) =>
      (∑ j ∈ jointABTPlanarCommonSlots s, (a.2 j:ℝ)) +
        (if 1-jointABTPlanarX s.2.2 a.1∈Icc c 1 then (a.2 (Fin.last _):ℝ) else 0)
    IsProbabilityMeasure ρ ∧
      (∀ᵐ a ∂ρ, 0≤a.2.1 ∧ a.2.2≤1) ∧
      Integrable (fun a : ℝ × ℝ × ℝ => max (a.1+a.2.2-d-1) 0) ρ ∧
      Integrable (fun a : ℝ × ℝ × ℝ => max (a.1+a.2.1-d) 0) ρ ∧
      (∫ a : ℝ × ℝ × ℝ, max (a.1+a.2.1-d) 0 ∂ρ) =
        jointMarkedPoissonHinge ν (fun x => (x.2:ℝ)) d ∧
      (∫ a : ℝ × ℝ × ℝ, max (a.1+a.2.2-d-1) 0 ∂ρ) =
        ∑' s, ∫ a, max (canonical s a-d-1) 0 ∂(jointABTPlanarStratumLaw c s).compProd (K s) := by
  classical
  intro ρ K canonical
  let r : NNReal := ⟨log (1/c), (log_pos ((one_lt_div cp).mpr (by simpa using cu))).le⟩
  let p : Measure (Icc c 1) := (r:ENNReal)⁻¹ • ν.toMeasure.fst
  have data := joint_abt_normalized_mark_disintegration c cp cu ν proj κ ker
  letI : IsProbabilityMeasure p := data.1
  letI (s : JointABTSharedStratum) : SFinite (jointABTPlanarStratumLaw c s) := by
    unfold jointABTPlanarStratumLaw
    infer_instance
  simpa only [ρ,K,canonical,jointABTPlanarScalarLaw,Set.mem_setOf_eq] using
    joint_abt_shared_scalar_law_from_symmetric_chart (jointABTPlanarStratumLaw c) κ
    (fun s => (jointABTPlanarBandLabels s).card+1) (fun s => (jointABTPlanarBandLabels s).card)
    (jointABTPlanarSlotLocation c cu.le) (joint_abt_planar_slot_location_measurable c cu.le)
    (fun _ => Fin.castSucc) (fun _ => Fin.castSucc_injective _)
    jointABTPlanarCommonSlots jointABTPlanarExtraSlots joint_abt_planar_stratum_slot_disjoint
    joint_abt_planar_stratum_slot_partition (fun _ => Fin.last _)
    (fun s => {q | 1-jointABTPlanarX s.2.2 q∈Icc c 1})
    (fun s => measurableSet_Icc.preimage
      ((measurable_const (a:=(1:ℝ))).sub (joint_abt_planar_X_measurable s.2.2)))
    (joint_abt_planar_stratum_partition c good).2 r p ν data.2.1
    (fun x => (x.2:ℝ)) (measurable_subtype_coe.comp measurable_snd)
    (fun x => x.2.2) d dp agree

end
end Erdos708
