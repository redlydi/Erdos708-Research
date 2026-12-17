import Erdos708.JointABTPlanarScalar
import Erdos708.JointABTBandProjected
import Erdos708.JointABTGoodChain
import Erdos708.JointABTSharedStrata
import Erdos708.JointABTMarkedWindowHinge
import Mathlib.Topology.Order.ProjIcc

namespace Erdos708
open MeasureTheory ProbabilityTheory Finset Set Real Filter
open scoped ENNReal Topology
noncomputable section

def jointABTChartMap {L B : Type*} (f : L → B) (x : ABTChart L) : ABTChart B :=
  ⟨x.1,f ∘ x.2⟩

theorem joint_abt_chart_map_measurable {L B : Type*} [MeasurableSpace L] [MeasurableSpace B]
    (f : L → B) (fm : Measurable f) : Measurable (jointABTChartMap f) := by
  intro s sm
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact ((abt_chart_mk_measurable n).comp (measurable_pi_iff.mpr (fun i =>
    fm.comp (measurable_pi_apply i)))) sm

theorem joint_abt_poisson_chart_map {L B : Type*} [MeasurableSpace L] [MeasurableSpace B]
    (r : NNReal) (p : Measure L) [IsProbabilityMeasure p] (f : L → B) (fm : Measurable f) :
    (abtFinitePoissonChart r p).map (jointABTChartMap f) =
      abtFinitePoissonChart r (p.map f) := by
  letI : IsProbabilityMeasure (p.map f) := ⟨by rw [Measure.map_apply fm MeasurableSet.univ,Set.preimage_univ,measure_univ]⟩
  rw [abtFinitePoissonChart,Measure.map_sum (joint_abt_chart_map_measurable f fm).aemeasurable,abtFinitePoissonChart]
  congr 1
  funext n
  rw [Measure.map_smul,Measure.map_map (joint_abt_chart_map_measurable f fm)
    (abt_chart_mk_measurable n)]
  have mp := measurePreserving_pi (fun _ : Fin n => p) (fun _ : Fin n => p.map f)
    (f := fun _ => f) (fun _ => ⟨fm,rfl⟩)
  rw [← mp.map_eq,Measure.map_map (abt_chart_mk_measurable n) mp.measurable]
  rfl

/-- Symmetric real band tests imply symmetric compact band tests by
clipping, whose value on all selected labels is unchanged. -/
theorem joint_abt_compact_band_tests_from_real {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (c : ℝ) (cp : 0<c) (cu : c<1)
    (ν : FiniteMeasure (JointActualRectangle c))
    (proj : ν.toMeasure.map (fun x : JointActualRectangle c => (x.1:ℝ)) =
      jointActualLocationIntensity c)
    (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (ker : ν.toMeasure.fst.compProd κ=ν.toMeasure)
    (chart : Ω → ABTChart ℝ) :
    let r : NNReal := ⟨log (1/c), (log_pos ((one_lt_div cp).mpr (by simpa using cu))).le⟩
    let p : Measure (Icc c 1) := (r:ENNReal)⁻¹ • ν.toMeasure.fst
    (∀ g : ABTChart ℝ → ENNReal, Measurable g →
      (∀ (k : ℕ) (x : Fin k → ℝ) (e : Equiv.Perm (Fin k)), g ⟨k,x ∘ e⟩=g ⟨k,x⟩) →
      (∫⁻ q, g (chart q) ∂μ) =
        ∫⁻ x, g x ∂abtFinitePoissonChart r ((r:ENNReal)⁻¹ • jointActualLocationIntensity c)) →
    (∀ g : ABTChart (Icc c 1) → ENNReal, Measurable g →
      (∀ (k : ℕ) (x : Fin k → Icc c 1) (e : Equiv.Perm (Fin k)), g ⟨k,x ∘ e⟩=g ⟨k,x⟩) →
      (∫⁻ q, g (jointABTChartMap (projIcc c 1 cu.le) (chart q)) ∂μ) =
        ∫⁻ x, g x ∂abtFinitePoissonChart r p) := by
  intro r p agree g gm gs
  have data := joint_abt_normalized_mark_disintegration c cp cu ν proj κ ker
  letI : IsProbabilityMeasure p := data.1
  let p' : Measure ℝ := (r:ENNReal)⁻¹ • jointActualLocationIntensity c
  have eq : p'=p.map (fun x : Icc c 1 => (x:ℝ)) := data.2.2.symm
  letI : IsProbabilityMeasure p' := ⟨by rw [eq,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    Set.preimage_univ,measure_univ]⟩
  have fm : Measurable (projIcc c 1 cu.le) := continuous_projIcc.measurable
  have back : p'.map (projIcc c 1 cu.le)=p := by
    rw [eq,Measure.map_map fm measurable_subtype_coe]
    have id' : (projIcc c 1 cu.le) ∘ (fun x : Icc c 1 => (x:ℝ)) = id := by
      funext x
      exact Subtype.ext (congrArg Subtype.val (projIcc_of_mem cu.le x.2))
    rw [id',Measure.map_id]
  have sym' (k : ℕ) (x : Fin k → ℝ) (e : Equiv.Perm (Fin k)) :
      g (jointABTChartMap (projIcc c 1 cu.le) ⟨k,x ∘ e⟩) =
        g (jointABTChartMap (projIcc c 1 cu.le) ⟨k,x⟩) :=
    gs k ((projIcc c 1 cu.le) ∘ x) e
  have h := agree _ (gm.comp (joint_abt_chart_map_measurable _ fm)) sym'
  change (∫⁻ q, g (jointABTChartMap (projIcc c 1 cu.le) (chart q)) ∂μ) =
    ∫⁻ x, g (jointABTChartMap (projIcc c 1 cu.le) x) ∂abtFinitePoissonChart r p' at h
  rw [h,← lintegral_map gm (joint_abt_chart_map_measurable _ fm),
    joint_abt_poisson_chart_map r p' _ fm,back]

/-- Exact finite labels for the full band in the original encoded planar
configuration: shifting the cumulative gap index by one is essential. -/
theorem joint_abt_planar_stratum_codes
    (c : ℝ) (cu : c≤1) (s : JointABTSharedStratum) (q : JointABTPlanarConfiguration)
    (hq : q∈jointABTPlanarStratum c s)
    (injective : Function.Injective (fun i : ℤ =>
      jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q))
    (range : Set.range (fun i : ℤ => jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q) =
      {j | jointABTPlanarActive q j})
    (spacing : ∀ i, jointABTPlanarGap i q=(jointABTPlanarOrdered (i+1) q).2) :
    let code := fun i : ℤ => jointABTIndex jointABTPlanarLogRate jointABTPlanarActive (i+1) q
    Function.Injective code ∧
    ((jointABTPlanarBandLabels s).image code : Set ℕ) =
      {j | jointABTPlanarActive q j ∧ (jointABTPlanarPoint j q).2∈Icc c 1} ∧
    ∀ i : Fin (jointABTPlanarBandLabels s).card,
      (jointABTPlanarSlotLocation c cu s i.castSucc q:ℝ) =
      (jointABTPlanarPoint (code (jointABTPlanarBandEnum s i)) q).2 := by
  intro code
  have ci : Function.Injective code := fun i j h => by
    have e := injective h
    omega
  have val (i : ℤ) : jointABTPlanarGap i q=(jointABTPlanarPoint (code i) q).2 := spacing i
  refine ⟨ci,?_,?_⟩
  · ext t
    change t∈(jointABTPlanarBandLabels s).image code ↔
      jointABTPlanarActive q t ∧ (jointABTPlanarPoint t q).2∈Icc c 1
    constructor
    · rintro ht
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
      refine ⟨?_,?_⟩
      · change code i ∈ {j | jointABTPlanarActive q j}
        rw [← range]
        exact ⟨i+1,rfl⟩
      · rw [← val]
        exact (joint_abt_planar_stratum_full_labels c s hq i).mp hi
    · rintro ⟨active,band⟩
      have hh : t ∈ {j | jointABTPlanarActive q j} := active
      rw [← range] at hh
      obtain ⟨i,rfl⟩ := hh
      have eq : code (i-1)=jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q := by
        dsimp [code]
        rw [sub_add_cancel]
      apply Finset.mem_image.mpr
      refine ⟨i-1,(joint_abt_planar_stratum_full_labels c s hq _).mpr ?_,eq⟩
      rw [val,eq]
      exact band
  · intro i
    rw [joint_abt_planar_slot_selected_location c _ s q hq,val]

/-- A symmetric test depends only on the finite indexed multiset,
not on the rank presentation or the enumeration chosen. -/
theorem joint_abt_symmetric_chart_eq_of_equiv {L R : Type*}
    (g : ABTChart L → R)
    (sym : ∀ (k : ℕ) (x : Fin k → L) (e : Equiv.Perm (Fin k)), g ⟨k,x ∘ e⟩=g ⟨k,x⟩)
    (k l : ℕ) (x : Fin k → L) (y : Fin l → L) (e : Fin k ≃ Fin l)
    (same : ∀ i, x i=y (e i)) :
    g ⟨k,x⟩=g ⟨l,y⟩ := by
  have eq := Fintype.card_congr e
  simp only [Fintype.card_fin] at eq
  subst l
  have f : x=y ∘ e := funext same
  rw [f,sym]

/-- The gap-index chart is a permutation of the planar code chart.
Labels are compared rather than lengths, so this is not a distinctness
assumption on the y-coordinate. -/
theorem joint_abt_planar_stratum_chart_align
    (c : ℝ) (cu : c≤1) (s : JointABTSharedStratum) (q : JointABTPlanarConfiguration)
    (hq : q∈jointABTPlanarStratum c s)
    (injective : Function.Injective (fun i : ℤ =>
      jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q))
    (range : Set.range (fun i : ℤ => jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q) =
      {j | jointABTPlanarActive q j})
    (spacing : ∀ i, jointABTPlanarGap i q=(jointABTPlanarOrdered (i+1) q).2)
    (g : ABTChart (Icc c 1) → ENNReal)
    (sym : ∀ (k : ℕ) (x : Fin k → Icc c 1) (e : Equiv.Perm (Fin k)), g ⟨k,x ∘ e⟩=g ⟨k,x⟩) :
    g ⟨(jointABTPlanarBandLabels s).card,
        fun j => jointABTPlanarSlotLocation c cu s j.castSucc q⟩ =
      g (jointABTChartMap (projIcc c 1 cu)
        (abtActualBandChart {x : ℝ×ℝ | x.2∈Icc c 1} q)) := by
  classical
  let code := fun i : ℤ => jointABTIndex jointABTPlanarLogRate jointABTPlanarActive (i+1) q
  let t := (jointABTPlanarBandLabels s).image code
  obtain ⟨ci,eq,read⟩ := joint_abt_planar_stratum_codes c cu s q hq injective range spacing
  have pt : q ∈ abtBandPattern {x : ℝ×ℝ | x.2∈Icc c 1} t := eq.symm
  rw [abt_actual_band_chart_on_pattern pt]
  let e : (jointABTPlanarBandLabels s : Type) ≃ (t : Type) := Equiv.ofBijective
    (fun i => ⟨code i,Finset.mem_image.mpr ⟨i,i.2,rfl⟩⟩)
    ⟨fun i j h => Subtype.ext (ci (congrArg Subtype.val h)), by
      intro j
      obtain ⟨i,hi,ej⟩ := Finset.mem_image.mp j.2
      exact ⟨⟨i,hi⟩,Subtype.ext ej⟩⟩
  let f := (jointABTPlanarBandEnum s).trans (e.trans t.equivFin)
  apply joint_abt_symmetric_chart_eq_of_equiv g sym _ _ _ _ f
  intro i
  apply Subtype.ext
  have h : (jointABTPlanarPoint (code (jointABTPlanarBandEnum s i)) q).2∈Icc c 1 := by
    rw [← read i]
    exact (jointABTPlanarSlotLocation c cu s i.castSucc q).2
  change (jointABTPlanarSlotLocation c cu s i.castSucc q:ℝ) =
    (projIcc c 1 cu (jointABTPlanarPoint (t.equivFin.symm (f i)) q).2 : ℝ)
  rw [show (t.equivFin.symm (f i) : ℕ) = code (jointABTPlanarBandEnum s i) by simp [f,e],
    projIcc_of_mem cu h,read]

/-- Transport the exact y-Poisson test through the actual countable
chart partition and the measurable compactification. -/
theorem joint_abt_planar_stratum_compact_agree
    (c : ℝ) (cp : 0<c) (cu : c<1) (ν : FiniteMeasure (JointActualRectangle c))
    (proj : ν.toMeasure.map (fun x : JointActualRectangle c => (x.1:ℝ)) =
      jointActualLocationIntensity c)
    (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (ker : ν.toMeasure.fst.compProd κ=ν.toMeasure)
    (good : ∀ᵐ q ∂jointABTPlanarLaw,
      {i : ℤ | jointABTPlanarGap i q ∈ Icc c 1}.Finite ∧ ∃! k : ℤ, jointABTCutEvent k q)
    (geometry : ∀ᵐ q ∂jointABTPlanarLaw,
      Function.Injective (fun i : ℤ => jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q) ∧
      Set.range (fun i : ℤ => jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q) =
        {j | jointABTPlanarActive q j} ∧
      ∀ i, jointABTPlanarGap i q=(jointABTPlanarOrdered (i+1) q).2) :
    let r : NNReal := ⟨log (1/c), (log_pos ((one_lt_div cp).mpr (by simpa using cu))).le⟩
    let p : Measure (Icc c 1) := (r:ENNReal)⁻¹ • ν.toMeasure.fst
    let chart := abtActualBandChart {x : ℝ×ℝ | x.2∈Icc c 1}
    (∀ g : ABTChart ℝ → ENNReal, Measurable g →
      (∀ (k : ℕ) (x : Fin k → ℝ) (e : Equiv.Perm (Fin k)), g ⟨k,x ∘ e⟩=g ⟨k,x⟩) →
      (∫⁻ q, g (chart q) ∂jointABTPlanarLaw) =
        ∫⁻ x, g x ∂abtFinitePoissonChart r ((r:ENNReal)⁻¹ • jointActualLocationIntensity c)) →
    (∀ g : ABTChart (Icc c 1) → ENNReal, Measurable g →
      (∀ (k : ℕ) (x : Fin k → Icc c 1) (e : Equiv.Perm (Fin k)), g ⟨k,x ∘ e⟩=g ⟨k,x⟩) →
      (∑' s : JointABTSharedStratum, ∫⁻ q, g ⟨(jointABTPlanarBandLabels s).card,
        fun j => jointABTPlanarSlotLocation c cu.le s j.castSucc q⟩ ∂jointABTPlanarStratumLaw c s) =
        ∫⁻ x, g x ∂abtFinitePoissonChart r p) := by
  intro r p chart realAgree g gm gs
  have comp := joint_abt_compact_band_tests_from_real jointABTPlanarLaw c cp cu ν proj κ ker chart
    realAgree g gm gs
  rw [← comp,← (joint_abt_planar_stratum_partition c good).1,lintegral_sum_measure]
  apply tsum_congr
  intro s
  apply lintegral_congr_ae
  have meas := joint_abt_planar_stratum_measurable c s
  have hg := ae_mono (Measure.restrict_le_self (s := jointABTPlanarStratum c s)) geometry
  filter_upwards [ae_restrict_mem meas,hg] with q hq h
  exact joint_abt_planar_stratum_chart_align c cu.le s q hq h.1 h.2.1 h.2.2 g gs

/-- The actual closed y-band has finite intensity, with rate log(1/c).
The lower cutoff endpoint is null; closed and half-open versions
therefore agree for the marked limit. -/
theorem joint_abt_planar_y_band_mass (c : ℝ) (cp : 0<c) (cu : c≤1) :
    jointABTPlanarTail 0 {x : ℝ×ℝ | x.2∈Icc c 1} = ENNReal.ofReal (log (1/c)) := by
  have eq : {x : ℝ×ℝ | x.2∈Icc c 1} = Prod.snd ⁻¹' Icc c 1 := rfl
  rw [eq,← Measure.map_apply measurable_snd measurableSet_Icc,joint_abt_planar_tail_snd,
    jointABTProjectedTail,withDensity_apply _ measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc]
  have inter : Icc c (1:ℝ) ∩ Ioi 0 = Icc c 1 :=
    Set.inter_eq_left.mpr (fun x hx => cp.trans_le hx.1)
  rw [inter]
  simp only [zero_mul,neg_zero,exp_zero,one_div]
  have int : IntegrableOn (fun x : ℝ => x⁻¹) (Icc c 1) :=
    (continuousOn_id.inv₀ (fun x hx => (cp.trans_le hx.1).ne')).integrableOn_Icc
  have nonneg : 0 ≤ᵐ[volume.restrict (Icc c 1)] (fun x : ℝ => x⁻¹) :=
    (ae_restrict_mem measurableSet_Icc).mono (fun x hx => inv_nonneg.mpr (cp.le.trans hx.1))
  rw [← ofReal_integral_eq_lintegral_ofReal int nonneg,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le cu,integral_inv_of_pos cp zero_lt_one,one_div]

/-- Finiteness of the actual code window transfers to the gap-index
window via the injective +1 shifted index map, before choosing strata. -/
theorem joint_abt_ae_planar_gap_band_finite (c : ℝ) (cp : 0<c) (cu : c≤1)
    (geometry : ∀ᵐ q ∂jointABTPlanarLaw,
      Function.Injective (fun i : ℤ => jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q) ∧
      Set.range (fun i : ℤ => jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q) =
        {j | jointABTPlanarActive q j} ∧
      ∀ i, jointABTPlanarGap i q=(jointABTPlanarOrdered (i+1) q).2) :
    ∀ᵐ q ∂jointABTPlanarLaw, {i : ℤ | jointABTPlanarGap i q∈Icc c 1}.Finite := by
  have finite := abt_ae_band_finite {x : ℝ×ℝ | x.2∈Icc c 1}
    (measurableSet_Icc.preimage measurable_snd)
    (by rw [joint_abt_planar_y_band_mass c cp cu]; exact ENNReal.ofReal_lt_top)
  filter_upwards [finite,geometry] with q fq h
  let code := fun i : ℤ => jointABTIndex jointABTPlanarLogRate jointABTPlanarActive (i+1) q
  have ci : Function.Injective code := fun i j he => by
    have e := h.1 he
    omega
  apply (fq.preimage ci.injOn).subset
  intro i hi
  change jointABTPlanarActive q (code i) ∧ (jointABTPlanarPoint (code i) q).2 ∈ Icc c 1
  refine ⟨?_,?_⟩
  · change code i ∈ {j | jointABTPlanarActive q j}
    rw [← h.2.1]
    exact ⟨i+1,rfl⟩
  · exact (h.2.2 i) ▸ hi

/-- Last point strictly below one, including the case that the next
point is exactly one. -/
theorem joint_abt_chain_cut_one (X : ℤ → ℝ) (mono : StrictMono X)
    (low : ∃ i, X i < 1) (high : ∃ i, 1 ≤ X i) :
    ∃! k : ℤ, X k < 1 ∧ 1 ≤ X (k+1) := by
  obtain ⟨j,hj⟩ := high
  obtain ⟨k,hk,hmax⟩ := Int.exists_greatest_of_bdd (P := fun i => X i < 1)
    ⟨j, fun i h => mono.le_iff_le.mp (h.le.trans hj)⟩ low
  have hn : 1 ≤ X (k+1) := by
    by_contra! h
    have := hmax _ h
    omega
  refine ⟨k,⟨hk,hn⟩,fun i hi => le_antisymm (hmax _ hi.1) ?_⟩
  by_contra! h
  have hki : i+1 ≤ k := by omega
  exact (not_lt_of_ge (hi.2.trans (mono.monotone hki))) hk

/-- The gap-index/code correspondence holds almost surely on the actual
planar Poisson configuration. -/
theorem joint_abt_ae_planar_gap_index_geometry :
    ∀ᵐ q ∂jointABTPlanarLaw,
      Function.Injective (fun i : ℤ =>
        jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q) ∧
      Set.range (fun i : ℤ => jointABTIndex jointABTPlanarLogRate jointABTPlanarActive i q) =
        {j | jointABTPlanarActive q j} ∧
      ∀ i, jointABTPlanarGap i q=(jointABTPlanarOrdered (i+1) q).2 := by
  filter_upwards [joint_abt_planar_chain_good] with q h
  obtain ⟨pos,_,_,ra,strict,fin,_,_,_,_⟩ := h
  refine ⟨fun i j eq => strict.injective (congrArg (fun k => (jointABTPlanarPoint k q).1) eq),ra,?_⟩
  intro i
  have act : jointABTPlanarActive q (jointABTIndex jointABTPlanarLogRate jointABTPlanarActive (i+1) q) := by
    change jointABTIndex jointABTPlanarLogRate jointABTPlanarActive (i+1) q ∈
      {j | jointABTPlanarActive q j}
    rw [← ra]
    exact ⟨i+1,rfl⟩
  exact joint_abt_planar_X_spacing q i (fin i) (pos _ act).2.le

/-- Almost surely the exact shared strata cover the actual planar law.
The finite full band comes from the y intensity, not just from the
geometry of the canonical unit interval. -/
theorem joint_abt_ae_planar_shared_good (c : ℝ) (cp : 0<c) (cu : c≤1) :
    ∀ᵐ q ∂jointABTPlanarLaw,
      {i : ℤ | jointABTPlanarGap i q ∈ Icc c 1}.Finite ∧ ∃! k : ℤ, jointABTCutEvent k q := by
  filter_upwards [joint_abt_ae_planar_gap_band_finite c cp cu joint_abt_ae_planar_gap_index_geometry,
    joint_abt_planar_chain_good] with q finite h
  obtain ⟨_,_,_,_,_,_,_,mono,lo,hi⟩ := h
  have low : ∃ i : ℤ, jointABTPlanarX i q < 1 :=
    (lo.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).exists
  have high : ∃ i : ℤ, 1 ≤ jointABTPlanarX i q :=
    ((tendsto_atTop.mp hi) 1).exists
  exact ⟨finite,joint_abt_chain_cut_one (fun i => jointABTPlanarX i q) mono low high⟩

/-- The actual closed y-band has exactly the compact symmetric Poisson
test law needed for the common-gap witness, without a residual y-law or
chart geometry assumption. -/
theorem joint_abt_planar_stratum_compact_agree_actual
    (c : ℝ) (cp : 0<c) (cu : c<1) (ν : FiniteMeasure (JointActualRectangle c))
    (proj : ν.toMeasure.map (fun x : JointActualRectangle c => (x.1:ℝ)) =
      jointActualLocationIntensity c)
    (κ : Kernel (Icc c 1) (Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (ker : ν.toMeasure.fst.compProd κ=ν.toMeasure) :
    let r : NNReal := ⟨log (1/c), (log_pos ((one_lt_div cp).mpr (by simpa using cu))).le⟩
    let p : Measure (Icc c 1) := (r:ENNReal)⁻¹ • ν.toMeasure.fst
    ∀ g : ABTChart (Icc c 1) → ENNReal, Measurable g →
      (∀ (k : ℕ) (x : Fin k → Icc c 1) (e : Equiv.Perm (Fin k)), g ⟨k,x ∘ e⟩=g ⟨k,x⟩) →
      (∑' s : JointABTSharedStratum, ∫⁻ q, g ⟨(jointABTPlanarBandLabels s).card,
        fun j => jointABTPlanarSlotLocation c cu.le s j.castSucc q⟩ ∂jointABTPlanarStratumLaw c s) =
        ∫⁻ x, g x ∂abtFinitePoissonChart r p := by
  apply joint_abt_planar_stratum_compact_agree c cp cu ν proj κ ker
    (joint_abt_ae_planar_shared_good c cp cu.le)
    joint_abt_ae_planar_gap_index_geometry
  intro g gm gs
  have pos : 0≤log (1/c) := (log_pos ((one_lt_div cp).mpr (by simpa using cu))).le
  simpa only [Real.toNNReal_of_nonneg pos,abtYBand] using
    abt_actual_y_band_poisson_symmetric c cp cu g gm gs

end
end Erdos708
