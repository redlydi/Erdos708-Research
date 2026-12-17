import Erdos708.JointABTBandTest
import Erdos708.JointABTIndexChart
import Erdos708.JointABTGenericVoid
namespace Erdos708
open MeasureTheory Set
open scoped ENNReal
noncomputable section

def abtBandCodes (S : Set (ℝ × ℝ)) (q : JointABTPlanarConfiguration) : Set ℕ :=
  {i | jointABTPlanarActive q i ∧ jointABTPlanarPoint i q ∈ S}

def abtBandPattern (S : Set (ℝ × ℝ)) (s : Finset ℕ) : Set JointABTPlanarConfiguration :=
  {q | abtBandCodes S q = (s : Set ℕ)}

theorem abt_band_pattern_measurable (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) (s : Finset ℕ) :
    MeasurableSet (abtBandPattern S s) := by
  let A (i : ℕ) := {q | jointABTPlanarActive q i} ∩ jointABTPlanarPoint i ⁻¹' S
  have ha (i : ℕ) : MeasurableSet (A i) :=
    (joint_abt_planar_active_measurable i).inter (joint_abt_planar_point_measurable i hS)
  classical
  convert (MeasurableSet.iInter fun i : ℕ =>
    by by_cases h : i ∈ s <;> simp [h,ha, (ha i).compl] :
    MeasurableSet (⋂ i : ℕ, if i ∈ s then A i else (A i)ᶜ)) using 1
  ext q
  simp only [abtBandPattern, mem_setOf_eq, mem_iInter]
  rw [Set.ext_iff]
  apply forall_congr'
  intro i
  by_cases h : i ∈ s <;> simp [h, A, abtBandCodes]

def abtBandCodesEquiv (S : Set (ℝ × ℝ)) (q : JointABTPlanarConfiguration) :
    abtBandSlots S q ≃ abtBandCodes S q := by
  classical
  apply Equiv.ofBijective (fun p =>
    ⟨Encodable.encode (p.val.1,p.val.2.val), (joint_abt_planar_active_encode _ _ _).mpr p.val.2.isLt,
      (joint_abt_planar_point_encode _ _ _).symm ▸ p.property⟩)
  constructor
  · intro p r h
    have eq := Encodable.encode_injective (congrArg Subtype.val h)
    apply Subtype.ext
    cases p with | mk p hp =>
     cases r with | mk r hr =>
      cases p with | mk k i =>
       cases r with | mk l j =>
        obtain rfl : k=l := congrArg Prod.fst eq
        obtain rfl : i=j := Fin.ext (congrArg Prod.snd eq)
        rfl
  · rintro ⟨t,ht,hs⟩
    obtain ⟨he,hj⟩ := ht
    let k := (jointABTPlanarLabel t).1
    let j : Fin (q k).1 := ⟨(jointABTPlanarLabel t).2,hj⟩
    have hcode : Encodable.encode (k,j.val) = t := by simpa [k,j] using he
    have hpoint := joint_abt_planar_point_encode q k j
    rw [hcode] at hpoint
    exact ⟨⟨⟨k,j⟩,show (q k).2 j ∈ S from hpoint ▸ hs⟩,Subtype.ext hcode⟩

def abtBandPatternChart (s : Finset ℕ) (q : JointABTPlanarConfiguration) : ABTChart ℝ :=
  ⟨s.card, fun i => (jointABTPlanarPoint (s.equivFin.symm i).val q).2⟩

theorem abt_band_pattern_chart_measurable (s : Finset ℕ) :
    Measurable (abtBandPatternChart s) := by
  intro T ht
  exact (measurable_pi_lambda _ fun i =>
    (joint_abt_planar_point_measurable (s.equivFin.symm i).val).snd)
      (MeasurableSpace.measurableSet_iInf.mp ht s.card)

def abtActualBandChart (S : Set (ℝ × ℝ)) (q : JointABTPlanarConfiguration) : ABTChart ℝ := by
  classical
  exact if h : ∃ s : Finset ℕ, q ∈ abtBandPattern S s then abtBandPatternChart h.choose q
    else ⟨0, Fin.elim0⟩

theorem abt_actual_band_chart_on_pattern {S : Set (ℝ × ℝ)} {q : JointABTPlanarConfiguration}
    {s : Finset ℕ} (h : q ∈ abtBandPattern S s) :
    abtActualBandChart S q = abtBandPatternChart s q := by
  classical
  unfold abtActualBandChart
  split_ifs with he
  · have eq : he.choose = s := Finset.coe_injective (he.choose_spec.symm.trans h)
    rw [eq]
  · exact (he ⟨s,h⟩).elim

theorem abt_actual_band_chart_measurable (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    Measurable (abtActualBandChart S) := by
  classical
  intro T hT
  let E := ⋃ s : Finset ℕ, abtBandPattern S s
  have em : MeasurableSet E := MeasurableSet.iUnion (abt_band_pattern_measurable S hS)
  let d : ABTChart ℝ := ⟨0,Fin.elim0⟩
  have e : abtActualBandChart S ⁻¹' T =
      (⋃ s : Finset ℕ, abtBandPattern S s ∩ abtBandPatternChart s ⁻¹' T) ∪
        (if d ∈ T then Eᶜ else ∅) := by
    classical
    ext q
    by_cases h : q ∈ E
    · obtain ⟨s,hs⟩ := Set.mem_iUnion.mp h
      rw [Set.mem_preimage, abt_actual_band_chart_on_pattern hs]
      constructor
      · intro ht
        exact Or.inl (Set.mem_iUnion.mpr ⟨s,hs,ht⟩)
      · rintro (hw | hw)
        · obtain ⟨t,ht,hT⟩ := Set.mem_iUnion.mp hw
          have eq : t = s := Finset.coe_injective (ht.symm.trans hs)
          subst t
          exact hT
        · split_ifs at hw
          · exact (hw h).elim
          · exact hw.elim
    · have he : ¬∃ s : Finset ℕ, q ∈ abtBandPattern S s := fun w => h (Set.mem_iUnion.mpr w)
      have hd : abtActualBandChart S q = d := by simp [abtActualBandChart,he,d]
      simp only [Set.mem_preimage,hd,mem_union,mem_iUnion,mem_inter_iff]
      have hh : ¬∃ s : Finset ℕ, q ∈ abtBandPattern S s ∧ abtBandPatternChart s q ∈ T :=
        fun ⟨s,hs,_⟩ => he ⟨s,hs⟩
      simp only [hh,false_or]
      by_cases hg : d ∈ T <;> simp [hg,h]
  classical
  rw [e]
  apply MeasurableSet.union (MeasurableSet.iUnion fun s =>
    (abt_band_pattern_measurable S hS s).inter (abt_band_pattern_chart_measurable s hT))
  split_ifs
  · exact em.compl
  · exact MeasurableSet.empty

theorem abt_ae_band_finite (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hfin : jointABTPlanarTail 0 S < ⊤) :
    ∀ᵐ q ∂jointABTPlanarLaw, (abtBandCodes S q).Finite := by
  classical
  let W : (ℝ × ℝ) → ℝ≥0∞ := S.indicator (fun _ => 1)
  have wM : Measurable W := measurable_const.indicator hS
  let F : (ℝ × ℝ) × JointABTPlanarConfiguration → ℝ≥0∞ := W ∘ Prod.fst
  have FM : Measurable F := wM.comp measurable_fst
  have I := joint_abt_global_mecke F FM
  have inner (x : ℝ × ℝ) : (∫⁻ q, F (x,q) ∂jointABTPlanarLaw) = W x := by
    change (∫⁻ _ : JointABTPlanarConfiguration, W x ∂jointABTPlanarLaw) = W x
    simp
  simp_rw [inner] at I
  have intW : (∫⁻ x, W x ∂jointABTPlanarTail 0) = jointABTPlanarTail 0 S := by
    rw [lintegral_indicator hS,lintegral_const, Measure.restrict_apply_univ,one_mul]
  rw [intW] at I
  have am := ae_lt_top (μ := jointABTPlanarLaw)
    (Measurable.ennreal_tsum (fun k : ℤ => abt_global_delete_measurable k F FM))
    (fun h => hfin.ne (I.symm.trans h))
  filter_upwards [am] with q hq
  have sums : (∑' k : ℤ, abtGlobalDeleteSum k F q) =
      ∑' p : ABTSlot q, W (abtSlotPoint q p) := by
    rw [ENNReal.tsum_sigma']
    congr 1
    funext k
    simp [abtGlobalDeleteSum, abtChartDeleteSum, F, abtSlotPoint, tsum_fintype]
    rcases q k with ⟨j,z⟩
    cases j <;> simp
    try rfl
  rw [sums] at hq
  change (abtBandCodes S q).Finite
  apply Classical.byContradiction
  intro nf
  have inf : Infinite (abtBandCodes S q) := Set.infinite_coe_iff.mpr nf
  letI : Infinite (abtBandSlots S q) := Infinite.of_injective _ (abtBandCodesEquiv S q).symm.injective
  change (∑' p : ABTSlot q, {a : ABTSlot q | abtSlotPoint q a ∈ S}.indicator
    (fun _ => (1 : ℝ≥0∞)) p) < ⊤ at hq
  rw [← tsum_subtype] at hq
  change (∑' _ : abtBandSlots S q, (1 : ℝ≥0∞)) < ⊤ at hq
  rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hq
  exact (lt_irrefl _ hq)

theorem abt_band_pattern_of_finite (S : Set (ℝ × ℝ)) (q : JointABTPlanarConfiguration)
    (h : (abtBandCodes S q).Finite) : q ∈ abtBandPattern S h.toFinset :=
  h.coe_toFinset.symm

def abtBandFiniteEvent (S : Set (ℝ × ℝ)) : Set JointABTPlanarConfiguration :=
  ⋃ s : Finset ℕ, abtBandPattern S s

theorem abt_band_finite_event_measurable (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    MeasurableSet (abtBandFiniteEvent S) := MeasurableSet.iUnion (abt_band_pattern_measurable S hS)

theorem abt_ae_band_finite_event (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hfin : jointABTPlanarTail 0 S < ⊤) : ∀ᵐ q ∂jointABTPlanarLaw, q ∈ abtBandFiniteEvent S :=
  (abt_ae_band_finite S hS hfin).mono fun q h =>
    Set.mem_iUnion.mpr ⟨_, abt_band_pattern_of_finite S q h⟩

theorem abt_chart_rank_measurable :
    Measurable (fun z : ABTChart ℝ => z.1) := by
  intro T _
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet { z : Fin n → ℝ | n ∈ T }
  exact MeasurableSet.const _

def abtBandFinEquiv (S : Set (ℝ × ℝ)) (q : JointABTPlanarConfiguration)
    (s : Finset ℕ) (h : q ∈ abtBandPattern S s) : Fin s.card ≃ abtBandSlots S q :=
  s.equivFin.symm.trans ((Equiv.setCongr (show (s : Set ℕ) = abtBandCodes S q from h.symm)).trans
    (abtBandCodesEquiv S q).symm)

theorem abt_band_fin_equiv_point (S : Set (ℝ × ℝ)) (q : JointABTPlanarConfiguration)
    (s : Finset ℕ) (h : q ∈ abtBandPattern S s) (i : Fin s.card) :
    abtSlotPoint q (abtBandFinEquiv S q s h i).val = jointABTPlanarPoint (s.equivFin.symm i).val q := by
  have e := (abtBandCodesEquiv S q).apply_symm_apply
    ((Equiv.setCongr (show (s : Set ℕ) = abtBandCodes S q from h.symm)) (s.equivFin.symm i))
  have ee : Encodable.encode ((abtBandFinEquiv S q s h i).val.1,
      (abtBandFinEquiv S q s h i).val.2.val) = (s.equivFin.symm i).val := congrArg Subtype.val e
  rw [←ee]
  exact (joint_abt_planar_point_encode _ _ _).symm

theorem abt_actual_band_chart_janossy (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (hfin : jointABTPlanarTail 0 S < ⊤)
    (g : ABTChart ℝ → ℝ≥0∞) (hg : Measurable g)
    (sym : ∀ (n : ℕ) (z : Fin n → ℝ) (π : Equiv.Perm (Fin n)), g ⟨n,z ∘ π⟩ = g ⟨n,z⟩)
    (n : ℕ) :
    (∫⁻ q, {q | (abtActualBandChart S q).1 = n}.indicator (g ∘ abtActualBandChart S) q
      ∂jointABTPlanarLaw) =
      (n.factorial : ℝ≥0∞)⁻¹ *
        ((∫⁻ z : Fin n → ℝ × ℝ, g ⟨n, fun i => (z i).2⟩
            ∂Measure.pi (fun _ : Fin n => (jointABTPlanarTail 0).restrict S)) *
          ENNReal.ofReal (Real.exp (-(jointABTPlanarTail 0 S).toReal))) := by
  classical
  let R : Set JointABTPlanarConfiguration := {q | (abtActualBandChart S q).1 = n}
  let E := abtBandFiniteEvent S
  let G := (R ∩ E).indicator (g ∘ abtActualBandChart S)
  have hc := abt_actual_band_chart_measurable S hS
  have hm : MeasurableSet R := (abt_chart_rank_measurable.comp hc) (measurableSet_singleton n)
  have gm : Measurable G := (hg.comp hc).indicator (hm.inter (abt_band_finite_event_measurable S hS))
  have eq {q : JointABTPlanarConfiguration} {s : Finset ℕ} (hs : q ∈ abtBandPattern S s) :
      abtActualBandChart S q = ⟨s.card, fun i =>
        (abtSlotPoint q (abtBandFinEquiv S q s hs i).val).2⟩ := by
    rw [abt_actual_band_chart_on_pattern hs]
    unfold abtBandPatternChart
    apply congrArg (Sigma.mk s.card)
    funext i
    rw [abt_band_fin_equiv_point]
  have yes (q : JointABTPlanarConfiguration) (e : Fin n ≃ abtBandSlots S q) :
      G q = g ⟨n,fun i => (abtSlotPoint q (e i).val).2⟩ := by
    letI : Finite (abtBandCodes S q) := Finite.of_injective _ ((abtBandCodesEquiv S q).symm.trans e.symm).injective
    have H : (abtBandCodes S q).Finite := Set.toFinite _
    let s := H.toFinset
    have hs := abt_band_pattern_of_finite S q H
    let e' := abtBandFinEquiv S q s hs
    have hn : n = s.card := by
      simpa using Fintype.card_congr (e.trans e'.symm)
    have mem : q ∈ R ∩ E := ⟨by change (abtActualBandChart S q).1 = n; rw [eq hs]; exact hn.symm,
       Set.mem_iUnion.mpr ⟨s,hs⟩⟩
    rw [show G q = (R ∩ E).indicator (g ∘ abtActualBandChart S) q from rfl,Set.indicator_of_mem mem]
    change g (abtActualBandChart S q) = _
    rw [eq hs]
    have helper (m j : ℕ) (h : j = m) (a : Fin m ≃ abtBandSlots S q)
        (b : Fin j ≃ abtBandSlots S q) :
        g ⟨m,fun i => (abtSlotPoint q (a i).val).2⟩ =
          g ⟨j,fun i => (abtSlotPoint q (b i).val).2⟩ := by
      cases h
      simpa [Function.comp_def] using
        (sym m (fun i => (abtSlotPoint q (a i).val).2) (b.trans a.symm)).symm
    exact helper s.card n hn e' e
  have no (q : JointABTPlanarConfiguration) (hn : ¬Nonempty (Fin n ≃ abtBandSlots S q)) : G q = 0 := by
    apply Set.indicator_of_not_mem
    intro hq
    obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hq.2
    have rank := hq.1
    change (abtActualBandChart S q).1 = n at rank
    rw [eq hs] at rank
    exact hn ⟨(finCongr rank.symm).trans (abtBandFinEquiv S q s hs)⟩
  let f (z : Fin n → ℝ × ℝ) := g ⟨n, fun i => (z i).2⟩
  have fm : Measurable f := by
    apply (show Measurable (fun z : Fin n → ℝ => g ⟨n,z⟩) from fun T hT =>
      MeasurableSpace.measurableSet_iInf.mp (hg hT) n).comp
    exact measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd
  have fs (z : Fin n → ℝ × ℝ) (π : Equiv.Perm (Fin n)) : f (z ∘ π) = f z :=
    sym n (fun i => (z i).2) π
  have VE : abtBandVoid S = jointABTPlanarVoid S := by
    ext q
    exact ⟨fun h k i => h ⟨k,i⟩,fun h p => h p.1 p.2⟩
  have H := joint_abt_band_symmetric_test_law n S hS
    (VE.symm ▸ joint_abt_planar_void_measurable hS) f fm fs G gm yes no
  rw [VE, joint_abt_planar_void_probability hS hfin] at H
  rw [←H]
  apply lintegral_congr_ae
  filter_upwards [abt_ae_band_finite_event S hS hfin] with q hq
  by_cases hr : q ∈ R
  · exact (Set.indicator_of_mem hr _).trans (Set.indicator_of_mem (show q ∈ R ∩ E from ⟨hr,hq⟩) _).symm
  · exact (Set.indicator_of_not_mem hr _).trans
      (Set.indicator_of_not_mem (show q ∉ R ∩ E from fun h => hr h.1) _).symm

end
end Erdos708
