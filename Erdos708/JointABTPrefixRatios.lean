import Erdos708.JointStickInfiniteLimit
import Erdos708.JointABTConsecutiveRecovery
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace Erdos708
open Finset MeasureTheory Set
open scoped ENNReal
noncomputable section

/-- Descending positions obtained by successive multiplicative ratios,
starting from the fixed upper endpoint t. -/
def jointRatioLocations : (n : ℕ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _, _ => Fin.elim0
  | n+1, t, u => Fin.cons (t*u 0) (jointRatioLocations n (t*u 0) (Fin.tail u))

/-- The density of descending locations, expressed as iterated uniform
ratios. It will be identified with the projected Poisson prefix density. -/
def jointRatioLocationDensity : (n : ℕ) → ℝ → (Fin n → ℝ) → ℝ≥0∞
  | 0, _, _ => 1
  | n+1, t, x =>
    if x 0 ∈ Ioo 0 t then ENNReal.ofReal t⁻¹ *
      jointRatioLocationDensity n (x 0) (Fin.tail x) else 0

theorem joint_ratio_locations_measurable (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => jointRatioLocations n p.1 p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    apply measurable_pi_iff.mpr
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa only [jointRatioLocations,Fin.cons_zero] using
        ((measurable_fst : Measurable (Prod.fst : ℝ × (Fin (n+1) → ℝ) → ℝ)).mul
          ((measurable_pi_apply (0 : Fin (n+1))).comp measurable_snd))
    · have hd : Measurable (fun p : ℝ × (Fin (n+1) → ℝ) => p.1*p.2 0) :=
        measurable_fst.mul ((measurable_pi_apply (0 : Fin (n+1))).comp measurable_snd)
      have tl : Measurable (fun p : ℝ × (Fin (n+1) → ℝ) => Fin.tail p.2) :=
        measurable_pi_iff.mpr (fun (k : Fin n) => (measurable_pi_apply k.succ).comp measurable_snd)
      have h := (measurable_pi_apply i).comp (ih.comp (hd.prodMk tl))
      simpa only [jointRatioLocations,Fin.cons_succ] using h

theorem joint_ratio_location_density_measurable (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => jointRatioLocationDensity n p.1 p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    unfold jointRatioLocationDensity
    have m := (measurable_pi_apply (0 : Fin (n+1))).comp
      (measurable_snd : Measurable (Prod.snd : ℝ × (Fin (n+1) → ℝ) → Fin (n+1) → ℝ))
    refine Measurable.ite ((measurableSet_lt measurable_const m).inter
      (measurableSet_lt m measurable_fst)) (Measurable.mul
        (ENNReal.measurable_ofReal.comp measurable_fst.inv) (ih.comp (m.prodMk ?_))) measurable_const
    exact measurable_pi_iff.mpr fun k => (measurable_pi_apply k.succ).comp measurable_snd

/-- The absolute first position tU has constant density 1/t on (0,t). -/
theorem joint_ratio_uniform_lintegral (t : ℝ) (tp : 0<t) (f : ℝ → ℝ≥0∞) (fm : Measurable f) :
    (∫⁻ v, f (t*v) ∂jointStickUniform) = ENNReal.ofReal t⁻¹ * ∫⁻ x in Ioo 0 t, f x := by
  let G := (Ioo 0 t).indicator f
  have eq (v : ℝ) : (Ioo (0:ℝ) 1).indicator (fun z => f (t*z)) v = G (t*v) := by
    have h : v∈Ioo (0:ℝ) 1 ↔ t*v∈Ioo 0 t := by
      simp only [Set.mem_Ioo,mul_pos_iff_of_pos_left tp]
      have hh : t*v<t ↔ v<1 := by
        simpa only [mul_one] using (mul_lt_mul_left tp : t*v<t*1 ↔ v<1)
      rw [hh]
    by_cases v1 : v∈Ioo (0:ℝ) 1
    · rw [indicator_of_mem v1,show G (t*v)=f (t*v) from indicator_of_mem (h.mp v1) _]
    · rw [indicator_of_not_mem v1,show G (t*v)=0 from indicator_of_not_mem (fun z => v1 (h.mpr z)) _]
  change (∫⁻ v in Ioo (0:ℝ) 1, f (t*v)) = _
  rw [← lintegral_indicator measurableSet_Ioo]
  simp_rw [eq]
  have gm : Measurable G := fm.indicator measurableSet_Ioo
  rw [← lintegral_map (g := fun x : ℝ => t*x) gm (measurable_const.mul measurable_id)]
  change ∫⁻ y, G y ∂Measure.map (fun x : ℝ => t • x) volume = _
  rw [Measure.map_addHaar_smul volume tp.ne',Module.finrank_self,pow_one,abs_of_pos (inv_pos.mpr tp),lintegral_smul_measure]
  rw [lintegral_indicator measurableSet_Ioo]
  rfl


/-- Nonnegative finite product Fubini in head/tail coordinates. -/
theorem joint_ratio_product_lintegral (n : ℕ) (μ : Measure ℝ) [SigmaFinite μ]
    (f : (Fin (n+1) → ℝ) → ℝ≥0∞) (fm : Measurable f) :
    (∫⁻ u, f u ∂Measure.pi (fun _ => μ)) =
      ∫⁻ v, ∫⁻ w, f (Fin.cons v w) ∂Measure.pi (fun _ : Fin n => μ) ∂μ := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (0 : Fin (n+1))
  let C (p : ℝ × (Fin n → ℝ)) := f (E.symm p)
  have cm : Measurable C := fm.comp E.symm.measurable
  have em := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (0 : Fin (n+1)))
  calc
    _ = ∫⁻ x, C (E x) ∂Measure.pi (fun _ => μ) := by
      apply lintegral_congr
      intro x
      simp only [C,MeasurableEquiv.symm_apply_apply]
    _ = ∫⁻ y, C y ∂μ.prod (Measure.pi (fun _ : Fin n => μ)) := em.lintegral_comp cm
    _ = _ := by
      rw [lintegral_prod _ cm.aemeasurable]
      apply lintegral_congr
      intro v
      apply lintegral_congr
      intro w
      simp only [C,E,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv,
        Fin.insertNth_zero,Equiv.coe_fn_mk,cast_eq]

/-- Joint finite density of the descending locations obtained from iid
uniform ratios. This is a true density equality on arbitrary measurable
tests, not an assertion of independence from marginal densities. -/
theorem joint_ratio_locations_density_law (n : ℕ) (t : ℝ) (tp : 0<t)
    (f : (Fin n → ℝ) → ℝ≥0∞) (fm : Measurable f) :
    (∫⁻ u, f (jointRatioLocations n t u) ∂Measure.pi (fun _ => jointStickUniform)) =
      ∫⁻ x, f x*jointRatioLocationDensity n t x := by
  induction n generalizing t with
  | zero =>
    let x : Fin 0 → ℝ := Fin.elim0
    have eq (y : Fin 0 → ℝ) : f y=f x := congrArg f (Subsingleton.elim _ _)
    simp_rw [jointRatioLocations,jointRatioLocationDensity,mul_one,eq,lintegral_const,
      Measure.pi_empty_univ,mul_one]
    rw [volume_pi,Measure.pi_empty_univ,mul_one]
  | succ n ih =>
    let g (v : ℝ) (w : Fin n → ℝ) :=
      f (Fin.cons v (jointRatioLocations n v w))
    have gm : Measurable (fun p : ℝ × (Fin n → ℝ) => g p.1 p.2) := by
      apply fm.comp
      apply measurable_pi_iff.mpr
      intro k
      refine Fin.cases ?_ (fun i => ?_) k
      · exact measurable_fst
      · simp only [Fin.cons_succ]
        exact (measurable_pi_apply i).comp (joint_ratio_locations_measurable n)
    have outer : Measurable (fun v => ∫⁻ w, g v w
        ∂Measure.pi (fun _ : Fin n => jointStickUniform)) := gm.lintegral_prod_right'
    have mf : Measurable (fun u : Fin (n+1) → ℝ => f (jointRatioLocations (n+1) t u)) :=
      fm.comp ((joint_ratio_locations_measurable (n+1)).comp (measurable_const.prodMk measurable_id))
    rw [joint_ratio_product_lintegral n jointStickUniform _ mf]
    have first (u : ℝ) (w : Fin n → ℝ) :
        f (jointRatioLocations (n+1) t (Fin.cons u w)) = g (t*u) w := by
      simp only [jointRatioLocations,Fin.cons_zero,Fin.tail_cons,g]
    simp_rw [first]
    rw [joint_ratio_uniform_lintegral t tp _ outer]
    have cm (v : ℝ) : Measurable (fun w : Fin n → ℝ => Fin.cons (α := fun _ => ℝ) v w) := by
      apply measurable_pi_iff.mpr
      intro k
      refine Fin.cases ?_ (fun i => ?_) k
      · simpa only [Fin.cons_zero] using (measurable_const : Measurable (fun _ : Fin n → ℝ => v))
      · simpa only [Fin.cons_succ] using (measurable_pi_apply i (X := fun _ : Fin n => ℝ))
    have low (v : ℝ) (hv : v∈Ioo 0 t) :
        (∫⁻ w, g v w ∂Measure.pi (fun _ : Fin n => jointStickUniform)) =
          ∫⁻ y, f (Fin.cons v y)*jointRatioLocationDensity n v y := by
      exact ih v hv.1 (fun y => f (Fin.cons v y)) (fm.comp (cm v))
    have eq : (∫⁻ v in Ioo 0 t, ∫⁻ w, g v w ∂Measure.pi (fun _ : Fin n => jointStickUniform)) =
        ∫⁻ v in Ioo 0 t, ∫⁻ y, f (Fin.cons v y)*jointRatioLocationDensity n v y := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo 0 t))]
        with v hv
      exact low v hv
    have gf : Measurable (fun u : Fin (n+1) → ℝ => f u*jointRatioLocationDensity (n+1) t u) :=
      fm.mul ((joint_ratio_location_density_measurable (n+1)).comp (measurable_const.prodMk measurable_id))
    rw [eq]
    conv_rhs => rw [volume_pi,joint_ratio_product_lintegral n volume _ gf]
    have rhs (v : ℝ) :
      (∫⁻ w, f (Fin.cons v w)*jointRatioLocationDensity (n+1) t (Fin.cons v w)) =
       (Ioo 0 t).indicator (fun v => ENNReal.ofReal t⁻¹ *
        ∫⁻ y, f (Fin.cons v y)*jointRatioLocationDensity n v y) v := by
      by_cases vv : v∈Ioo 0 t
      · simp only [indicator_of_mem vv,jointRatioLocationDensity,Fin.cons_zero,
          if_pos vv,Fin.tail_cons,mul_left_comm (f (Fin.cons v _))]
        rw [lintegral_const_mul]
        exact (fm.comp (cm v)).mul
          ((joint_ratio_location_density_measurable n).comp (measurable_const.prodMk measurable_id))
      · simp [vv,jointRatioLocationDensity]
    apply Eq.trans _ (lintegral_congr rhs).symm
    rw [lintegral_indicator measurableSet_Ioo,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]


/-- The descending prefix density telescopes: every position except the
last contributes its reciprocal. -/
theorem joint_ratio_location_density_closed (n : ℕ) (t : ℝ) (x : Fin (n+1) → ℝ) :
    jointRatioLocationDensity (n+1) t x =
      if StrictAnti x ∧ (∀ i,0<x i) ∧ x 0<t then
        ENNReal.ofReal t⁻¹ * ∏ i : Fin n, ENNReal.ofReal (x i.castSucc)⁻¹ else 0 := by
  classical
  induction n generalizing t with
  | zero =>
    have key (i : Fin (0+1)) : i=0 := Fin.ext (by have := i.isLt; change _=0; omega)
    have sa : StrictAnti x := by intro a b h; rw [key a,key b] at h; exact (lt_irrefl _ h).elim
    have xpos : (∀ i,0<x i) ↔ 0<x 0 :=
      ⟨fun h => h _,fun h i => (key i).symm ▸ h⟩
    simp [jointRatioLocationDensity,sa,xpos,Set.mem_Ioo]
  | succ n ih =>
    let y : Fin (n+1) → ℝ := Fin.tail x
    have eq : (x 0∈Ioo 0 t ∧ StrictAnti y ∧ (∀ i,0<y i) ∧ y 0<x 0) ↔
        StrictAnti x ∧ (∀ i,0<x i) ∧ x 0<t := by
      constructor
      · rintro ⟨hh,ha,hp,hfirst⟩
        refine ⟨Fin.strictAnti_iff_succ_lt.mpr ?_,?_,hh.2⟩
        · intro i
          refine Fin.cases ?_ (fun k => ?_) i
          · exact hfirst
          · exact Fin.strictAnti_iff_succ_lt.mp ha k
        · intro i
          exact Fin.cases hh.1 hp i
      · rintro ⟨sa,sp,st⟩
        refine ⟨⟨sp 0,st⟩,fun i k hk => sa (Fin.succ_lt_succ_iff.mpr hk),fun k => sp k.succ,?_⟩
        exact sa (Fin.succ_pos _)
    change (if x 0∈Ioo 0 t then ENNReal.ofReal t⁻¹*jointRatioLocationDensity (n+1) (x 0) y else 0)=_
    rw [ih]
    by_cases h : x 0∈Ioo 0 t <;>
      by_cases k : StrictAnti y ∧ (∀ i,0<y i) ∧ y 0<x 0
    · rw [if_pos h,if_pos k,if_pos (eq.mp ⟨h,k⟩),Fin.prod_univ_succ]
      rfl
    · have nk : ¬(StrictAnti x ∧ (∀ i,0<x i) ∧ x 0<t) := fun z => k (eq.mpr z).2
      simp [h,k,nk]
    · have nk : ¬(StrictAnti x ∧ (∀ i,0<x i) ∧ x 0<t) := fun z => h (eq.mpr z).1
      simp [h,nk]
    · have nk : ¬(StrictAnti x ∧ (∀ i,0<x i) ∧ x 0<t) := fun z => h (eq.mpr z).1
      simp [h,nk]

/-- Recover the ratios from the actual descending prefix. -/
def jointRatioExtract : (n : ℕ) → ℝ → (Fin n → ℝ) → (Fin n → ℝ)
  | 0, _, _ => Fin.elim0
  | n+1, t, x => Fin.cons (x 0/t) (jointRatioExtract n (x 0) (Fin.tail x))

theorem joint_ratio_extract_measurable (n : ℕ) :
    Measurable (fun p : ℝ × (Fin n → ℝ) => jointRatioExtract n p.1 p.2) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    have hd := (measurable_pi_apply (0 : Fin (n+1))).comp
      (measurable_snd : Measurable (Prod.snd : ℝ × (Fin (n+1) → ℝ) → Fin (n+1) → ℝ))
    have tl : Measurable (fun p : ℝ × (Fin (n+1) → ℝ) => Fin.tail p.2) :=
      measurable_pi_iff.mpr (fun (k : Fin n) => (measurable_pi_apply k.succ).comp measurable_snd)
    apply measurable_pi_iff.mpr
    intro k
    refine Fin.cases ?_ (fun i => ?_) k
    · simpa only [jointRatioExtract,Fin.cons_zero] using hd.div measurable_fst
    · simpa only [jointRatioExtract,Fin.cons_succ] using
        (measurable_pi_apply i).comp (ih.comp (hd.prodMk tl))

theorem joint_ratio_extract_locations (n : ℕ) (t : ℝ) (u : Fin n → ℝ)
    (tp : 0<t) (up : ∀ i,0<u i) :
    jointRatioExtract n t (jointRatioLocations n t u)=u := by
  induction n generalizing t with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [jointRatioExtract,jointRatioLocations,Fin.cons_zero,Fin.tail_cons]
    rw [show t*u 0/t=u 0 by field_simp [tp.ne'],
      ih (t*u 0) (Fin.tail u) (mul_pos tp (up 0)) (fun k => up k.succ),Fin.cons_self_tail]

/-- An ordered descending prefix having the Poisson prefix density yields
iid uniform ratios, as an equality of actual measures. -/
theorem joint_ratio_extract_density_map (n : ℕ) (t : ℝ) (tp : 0<t) :
    (volume.withDensity (jointRatioLocationDensity n t)).map (jointRatioExtract n t) =
      Measure.pi (fun _ : Fin n => jointStickUniform) := by
  apply Measure.ext_of_lintegral _ _
  intro f fm
  have em : Measurable (jointRatioExtract n t) :=
    (joint_ratio_extract_measurable n).comp (measurable_const.prodMk measurable_id)
  have dm : Measurable (jointRatioLocationDensity n t) :=
    (joint_ratio_location_density_measurable n).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_map fm em]
  change (∫⁻ x, (f ∘ jointRatioExtract n t) x ∂volume.withDensity (jointRatioLocationDensity n t)) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ dm (fm.comp em)]
  simp only [Pi.mul_apply,mul_comm (jointRatioLocationDensity n t _)]
  rw [← joint_ratio_locations_density_law n t tp _ (fm.comp em)]
  apply lintegral_congr_ae
  have ae : ∀ᵐ u ∂(Measure.pi (fun _ : Fin n => jointStickUniform)), ∀ i, 0<u i := by
    apply Filter.eventually_all.mpr
    intro i
    exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => jointStickUniform) (i := i)).eventually
      ((ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Ioo (0:ℝ) 1))).mono
        (fun _ h => h.1))
  filter_upwards [ae] with u hu
  change f (jointRatioExtract n t (jointRatioLocations n t u)) = f u
  rw [joint_ratio_extract_locations n t u tp hu]



/-- Right-bracket test for exactly the last n+1 points strictly below t,
with the consecutive right neighbor at or above t. -/
def jointABTRightBracketTest (n : ℕ) (t : ℝ) (f : (Fin (n+1) → ℝ) → ℝ≥0∞)
    (z : Fin (n+2) → ℝ) : ℝ≥0∞ :=
  if z (Fin.last n).castSucc<t ∧ t≤z (Fin.last (n+1)) then
    f (fun k => z k.rev.castSucc) else 0

theorem joint_abt_right_bracket_test_measurable (n : ℕ) (t : ℝ)
    (f : (Fin (n+1) → ℝ) → ℝ≥0∞) (fm : Measurable f) :
    Measurable (jointABTRightBracketTest n t f) := by
  unfold jointABTRightBracketTest
  exact Measurable.ite ((measurableSet_lt (measurable_pi_apply _) measurable_const).inter
    (measurableSet_le measurable_const (measurable_pi_apply _)))
    (fm.comp (measurable_pi_iff.mpr (fun k => measurable_pi_apply k.rev.castSucc))) measurable_const

/-- In a consecutive chain the right endpoint integrates to 1/t and
leaves exactly the descending iid-ratio prefix density. -/
theorem joint_abt_right_bracket_density_pointwise (n : ℕ) (t : ℝ)
    (f : (Fin (n+1) → ℝ) → ℝ≥0∞) (r : ℝ) (x : Fin (n+1) → ℝ) :
    let z := Fin.snoc (fun k => x k.rev) r
    jointABTRightBracketTest n t f z * jointABTConsecutiveDensity n z =
      (Ici t).indicator (fun r => ENNReal.ofReal ((r^2)⁻¹)) r *
      (if StrictAnti x ∧ (∀ i,0<x i) ∧ x 0<t then
        f x*∏ i : Fin n, ENNReal.ofReal (x i.castSucc)⁻¹ else 0) := by
  classical
  intro z
  have zl : z (Fin.last (n+1))=r := Fin.snoc_last _ _
  have zm : z (Fin.last n).castSucc=x 0 := by
    simp only [z,Fin.snoc_castSucc,Fin.rev_last]
  have zf : (fun k : Fin (n+1) => z k.rev.castSucc)=x := by
    funext k
    simp only [z,Fin.snoc_castSucc,Fin.rev_rev]
  have z0 : z 0=x (Fin.last n) := by
    have hz : (0 : Fin (n+2))=(0 : Fin (n+1)).castSucc := rfl
    rw [hz]
    simp only [z,Fin.snoc_castSucc,Fin.rev_zero]
  have eq (h : x 0<t ∧ t≤r) :
      StrictMono z ∧ 0<z 0 ↔ StrictAnti x ∧ ∀ i,0<x i := by
    constructor
    · rintro ⟨inc,zp⟩
      have anti : StrictAnti x := by
        intro a b ab
        rw [← congrFun zf a,← congrFun zf b]
        exact inc (Fin.castSucc_lt_castSucc_iff.mpr (Fin.rev_lt_rev.mpr ab))
      have p := z0 ▸ zp
      exact ⟨anti,fun i => p.trans_le (anti.antitone (Fin.le_last i))⟩
    · rintro ⟨anti,pos⟩
      refine ⟨Fin.strictMono_iff_lt_succ.mpr (fun i => ?_),z0.symm ▸ pos _⟩
      refine Fin.lastCases ?_ (fun k => ?_) i
      · change z (Fin.last n).castSucc < z (Fin.last n).succ
        rw [Fin.succ_last,zm,zl]
        exact h.1.trans_le h.2
      · have hk : k.castSucc.succ = k.succ.castSucc := rfl
        rw [hk]
        simp only [z,Fin.snoc_castSucc]
        exact anti (Fin.rev_lt_rev.mpr (Fin.castSucc_lt_succ _))
  have pf :
      (∏ i : Fin n, ENNReal.ofReal (z ⟨i.val+1,by omega⟩)⁻¹) =
        ∏ i : Fin n, ENNReal.ofReal (x i.castSucc)⁻¹ := by
    apply prod_equiv Fin.revPerm (by simp)
    intro k _
    change ENNReal.ofReal (z k.succ.castSucc)⁻¹=_
    simp only [z,Fin.snoc_castSucc,Fin.rev_succ,Fin.revPerm_apply]
  by_cases h : x 0<t ∧ t≤r
  · have ss : StrictMono z ∧ 0 < z ⟨0, by omega⟩ ↔ StrictAnti x ∧ ∀ i, 0<x i := eq h
    have p : z ⟨n+1,by omega⟩=r := zl
    simp only [jointABTRightBracketTest,zm,zl,zf,if_pos h,indicator_of_mem
      (show r∈Ici t from h.2),jointABTConsecutiveDensity,ss,pf,p,h.1,and_true]
    by_cases q : StrictAnti x ∧ ∀ i,0<x i
    · simp [q,h.2,mul_assoc,mul_left_comm,mul_comm]
    · simp [q]
  · have hh : ¬(z (Fin.last n).castSucc<t ∧ t≤z (Fin.last (n+1))) := by simpa [zm,zl] using h
    rw [jointABTRightBracketTest,if_neg hh,zero_mul]
    by_cases rr : t≤r
    · have xx : ¬x 0<t := fun l => h ⟨l,rr⟩
      simp [xx]
    · simp [indicator_of_not_mem (show r∉Ici t from rr)]


/-- Product Lebesgue coordinates for a descending prefix and its right
neighbor. Reversal is a finite measure-preserving permutation. -/
def jointABTRightChart (n : ℕ) :
    (Fin (n+2) → ℝ) ≃ᵐ ℝ × (Fin (n+1) → ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+2) => ℝ) (Fin.last (n+1))).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => ℝ) Fin.revPerm))

theorem joint_abt_right_chart_volume (n : ℕ) :
    MeasurePreserving (jointABTRightChart n) volume volume :=
  (((MeasurePreserving.id volume).prod
    (volume_measurePreserving_piCongrLeft (fun _ : Fin (n+1) => ℝ) Fin.revPerm)).comp
      (volume_preserving_piFinSuccAbove (fun _ => ℝ) (Fin.last (n+1))))

theorem joint_abt_right_chart_inv (n : ℕ) (r : ℝ) (x : Fin (n+1) → ℝ) :
    (jointABTRightChart n).symm (r,x)=Fin.snoc (fun k => x k.rev) r := by
  apply (jointABTRightChart n).injective
  rw [MeasurableEquiv.apply_symm_apply]
  let z : Fin (n+2) → ℝ := Fin.snoc (fun k => x k.rev) r
  change (r,x) = (jointABTRightChart n) z
  apply Prod.ext
  · change r=z (Fin.last (n+1))
    simp only [z,Fin.snoc_last]
  · funext i
    have h := MeasurableEquiv.piCongrLeft_apply_apply Fin.revPerm
      (β := fun _ : Fin (n+1) => ℝ) (fun k => z ((Fin.last (n+1)).succAbove k)) i.rev
    change x i = MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => ℝ) Fin.revPerm
      (fun k => z ((Fin.last (n+1)).succAbove k)) i
    simpa only [Fin.revPerm_apply,Fin.rev_rev,z,Fin.succAbove_last,Fin.snoc_castSucc] using h.symm

/-- Integrating out the right neighbor of the cut leaves the density
of the iid-uniform-ratio descending prefix. -/
theorem joint_abt_right_bracket_density_integral (n : ℕ) (t : ℝ) (tp : 0<t)
    (f : (Fin (n+1) → ℝ) → ℝ≥0∞) (fm : Measurable f) :
    (∫⁻ z, jointABTRightBracketTest n t f z*jointABTConsecutiveDensity n z) =
      ∫⁻ x, f x*jointRatioLocationDensity (n+1) t x := by
  let L (r : ℝ) := (Ici t).indicator (fun r => ENNReal.ofReal ((r^2)⁻¹)) r
  let Q (x : Fin (n+1) → ℝ) :=
    if StrictAnti x ∧ (∀ i,0<x i) ∧ x 0<t then
      f x*∏ i : Fin n, ENNReal.ofReal (x i.castSucc)⁻¹ else 0
  let F (z : Fin (n+2) → ℝ) := jointABTRightBracketTest n t f z*jointABTConsecutiveDensity n z
  have fm' : Measurable F := (joint_abt_right_bracket_test_measurable n t f fm).mul
    (joint_abt_consecutive_density_measurable n)
  have lm : Measurable L :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).inv)).indicator measurableSet_Ici
  have qm : Measurable Q := by
    have anti : MeasurableSet {x : Fin (n+1) → ℝ | StrictAnti x} := by
      rw [show {x : Fin (n+1) → ℝ | StrictAnti x} =
          ⋂ i : Fin (n+1), ⋂ j : Fin (n+1), {x | i<j → x j<x i} by ext x; simp [StrictAnti]]
      apply MeasurableSet.iInter
      intro i
      apply MeasurableSet.iInter
      intro j
      by_cases h : i<j
      · simpa only [h,true_implies] using measurableSet_lt
          (measurable_pi_apply j : Measurable (fun x : Fin (n+1) → ℝ => x j)) (measurable_pi_apply i)
      · simp [h]
    have pos : MeasurableSet {x : Fin (n+1) → ℝ | ∀ i,0<x i} := by
      rw [show {x : Fin (n+1) → ℝ | ∀ i,0<x i} = ⋂ i : Fin (n+1), {x | 0<x i} by ext x; simp]
      exact MeasurableSet.iInter (fun i => measurableSet_lt measurable_const (measurable_pi_apply i))
    have top : MeasurableSet {x : Fin (n+1) → ℝ | x 0<t} :=
      measurableSet_lt (measurable_pi_apply _) measurable_const
    exact Measurable.ite (anti.inter (pos.inter top))
      (fm.mul (Finset.measurable_prod _ (fun i _ =>
        ((measurable_pi_apply i.castSucc).inv).ennreal_ofReal))) measurable_const
  have R : (∫⁻ r,L r)=ENNReal.ofReal t⁻¹ := by
    dsimp only [L]
    rw [lintegral_indicator measurableSet_Ici,← restrict_Ioi_eq_restrict_Ici]
    exact joint_abt_right_neighbor_lintegral t tp
  have mp := (joint_abt_right_chart_volume n).symm (jointABTRightChart n)
  change (∫⁻ z,F z)=_
  rw [← mp.lintegral_comp fm']
  have D (p : ℝ × (Fin (n+1) → ℝ)) : F ((jointABTRightChart n).symm p)=L p.1*Q p.2 := by
    obtain ⟨r,x⟩ := p
    rw [joint_abt_right_chart_inv]
    exact joint_abt_right_bracket_density_pointwise n t f r x
  simp_rw [D]
  rw [Measure.volume_eq_prod ℝ (Fin (n+1) → ℝ),lintegral_prod_mul (f := L) (g := Q)
    lm.aemeasurable qm.aemeasurable,R,← lintegral_const_mul _ qm]
  apply lintegral_congr
  intro x
  unfold Q
  rw [joint_ratio_location_density_closed]
  split_ifs with h
  · ring
  · simp


/-- The selected top position and predecessors, read from an indexed
chain at its strict cut. -/
def jointABTDescendingPrefix (z : ℤ → ℝ) (i : ℤ) (n : ℕ) : Fin n → ℝ :=
  fun k => z (i-(k.val:ℤ))

/-- The strict cut below t exists for an ordered chain unbounded on both
sides of t. -/
theorem joint_abt_strict_chain_cut (z : ℤ → ℝ) (mono : StrictMono z) (t : ℝ)
    (low : ∃ i, z i<t) (high : ∃ i, t≤z i) :
    ∃! i : ℤ, z i<t ∧ t≤z (i+1) := by
  obtain ⟨j,hj⟩ := high
  obtain ⟨i,hi,top⟩ := Int.exists_greatest_of_bdd (P := fun i => z i<t)
    ⟨j,fun k hk => (mono.lt_iff_lt.mp (hk.trans_le hj)).le⟩ low
  have next : t≤z (i+1) := by
    by_contra! h
    have := top _ h
    omega
  refine ⟨i,⟨hi,next⟩,fun k hk => le_antisymm (top _ hk.1) ?_⟩
  by_contra! h
  have hi' : k + 1 ≤ i := by omega
  exact (not_lt_of_ge (hk.2.trans (mono.monotone hi'))) hi

/-- On each ordered realization, summing the right-bracket test over
consecutive tuples selects exactly the descending prefix. -/
theorem joint_abt_right_bracket_tsum (z : ℤ → ℝ) (mono : StrictMono z) (t : ℝ)
    (i : ℤ) (hi : z i<t ∧ t≤z (i+1))
    (n : ℕ) (f : (Fin (n+1) → ℝ) → ℝ≥0∞) :
    (∑' k : ℤ, jointABTRightBracketTest n t f (jointABTChainTuple z n k)) =
      f (jointABTDescendingPrefix z i (n+1)) := by
  have uniq (j : ℤ) (hj : z j<t ∧ t≤z (j+1)) : j=i := by
    apply le_antisymm
    · by_contra! h
      exact (not_lt_of_ge (hi.2.trans (mono.monotone (by omega)))) hj.1
    · by_contra! h
      exact (not_lt_of_ge (hj.2.trans (mono.monotone (by omega)))) hi.1
  have test (k : ℤ) :
      jointABTRightBracketTest n t f (jointABTChainTuple z n k) =
        if k+(n:ℤ)=i then f (jointABTDescendingPrefix z i (n+1)) else 0 := by
    have eq : (jointABTChainTuple z n k (Fin.last n).castSucc<t ∧
        t≤jointABTChainTuple z n k (Fin.last (n+1))) ↔ k+(n:ℤ)=i := by
      change z (k+(n:ℤ))<t ∧ t≤z (k+((n+1:ℕ):ℤ)) ↔ _
      rw [Nat.cast_add,Nat.cast_one,← add_assoc]
      exact ⟨uniq _,fun h => h.symm ▸ hi⟩
    unfold jointABTRightBracketTest
    simp only [eq]
    by_cases h : k+(n:ℤ)=i
    · rw [if_pos h,if_pos h]
      congr 1
      funext a
      unfold jointABTChainTuple jointABTDescendingPrefix
      congr 1
      have vv : a.rev.val=n-a.val := by simp [Fin.rev]
      change k+(a.rev.val:ℤ)=i-(a.val:ℤ)
      rw [vv,Nat.cast_sub (Nat.le_of_lt_succ a.isLt)]
      omega
    · simp [h]
  simp_rw [test]
  rw [tsum_eq_single (i-(n:ℤ))]
  · have hh : i-(n:ℤ)+(n:ℤ)=i := by ring
    simp [hh]
  · intro k hk
    have no : ¬ k+(n:ℤ)=i := fun h => hk (by omega)
    exact if_neg no

/-- A chain with the checked consecutive intensity has the ratio-location
density for its actual ordered prefix at t. -/
theorem joint_abt_actual_prefix_law {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z : Ω → ℤ → ℝ) (zm : ∀ i, Measurable fun ω => z ω i)
    (i : Ω → ℤ) (im : Measurable i) (t : ℝ) (tp : 0<t)
    (ordered : ∀ᵐ ω ∂μ, StrictMono (z ω) ∧ z ω (i ω)<t ∧ t≤z ω (i ω+1))
    (n : ℕ)
    (law : Measure.sum (fun k : ℤ => Measure.map (fun ω => jointABTChainTuple (z ω) n k) μ) =
      volume.withDensity (jointABTConsecutiveDensity n)) :
    μ.map (fun ω => jointABTDescendingPrefix (z ω) (i ω) (n+1)) =
      volume.withDensity (jointRatioLocationDensity (n+1) t) := by
  apply Measure.ext_of_lintegral _ _
  intro f fm
  have mm : Measurable (fun ω => jointABTDescendingPrefix (z ω) (i ω) (n+1)) := by
    apply measurable_pi_iff.mpr
    intro k
    unfold jointABTDescendingPrefix
    have e : Measurable (fun p : Ω × ℤ => z p.1 (p.2-(k.val:ℤ))) :=
      measurable_from_prod_countable (fun l => zm (l-(k.val:ℤ)))
    exact e.comp (measurable_id.prodMk im)
  have dm : Measurable (jointRatioLocationDensity (n+1) t) :=
    (joint_ratio_location_density_measurable (n+1)).comp (measurable_const.prodMk measurable_id)
  rw [lintegral_map fm mm,lintegral_withDensity_eq_lintegral_mul _ dm fm]
  let F := jointABTRightBracketTest n t f
  have Fm : Measurable F := joint_abt_right_bracket_test_measurable n t f fm
  have zm' (k : ℤ) : Measurable (fun ω => jointABTChainTuple (z ω) n k) :=
    measurable_pi_iff.mpr (fun j => zm (k+(j.val:ℤ)))
  have eq : (∫⁻ ω,f (jointABTDescendingPrefix (z ω) (i ω) (n+1)) ∂μ) =
      ∫⁻ ω, ∑' k : ℤ, F (jointABTChainTuple (z ω) n k) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ordered] with a ha
    exact (joint_abt_right_bracket_tsum (z a) ha.1 t (i a) ha.2 n f).symm
  rw [eq,lintegral_tsum (f := fun k ω => F (jointABTChainTuple (z ω) n k))
    (fun k => (Fm.comp (zm' k)).aemeasurable)]
  have te : (∑' k : ℤ, ∫⁻ ω,F (jointABTChainTuple (z ω) n k) ∂μ) =
      ∫⁻ z',F z' ∂Measure.sum (fun k : ℤ => Measure.map (fun ω => jointABTChainTuple (z ω) n k) μ) := by
    rw [lintegral_sum_measure]
    apply tsum_congr
    intro k
    exact (lintegral_map Fm (zm' k)).symm
  rw [te,law,lintegral_withDensity_eq_lintegral_mul _ (joint_abt_consecutive_density_measurable n) Fm]
  simp only [Pi.mul_apply,F]
  convert joint_abt_right_bracket_density_integral n t tp f fm using 1 <;>
    apply lintegral_congr <;> intro a <;> exact mul_comm _ _

/-- The ratios for the actual descending prefix of the Poisson chain,
not a new independent auxiliary stick, have the iid uniform law. -/
theorem joint_abt_actual_prefix_ratios_iid {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z : Ω → ℤ → ℝ) (zm : ∀ i, Measurable fun ω => z ω i)
    (i : Ω → ℤ) (im : Measurable i) (t : ℝ) (tp : 0<t)
    (ordered : ∀ᵐ ω ∂μ, StrictMono (z ω) ∧ z ω (i ω)<t ∧ t≤z ω (i ω+1))
    (n : ℕ)
    (law : Measure.sum (fun k : ℤ => Measure.map (fun ω => jointABTChainTuple (z ω) n k) μ) =
      volume.withDensity (jointABTConsecutiveDensity n)) :
    μ.map (fun ω => jointRatioExtract (n+1) t (jointABTDescendingPrefix (z ω) (i ω) (n+1))) =
      Measure.pi (fun _ : Fin (n+1) => jointStickUniform) := by
  have mm : Measurable (fun ω => jointABTDescendingPrefix (z ω) (i ω) (n+1)) := by
    apply measurable_pi_iff.mpr
    intro k
    unfold jointABTDescendingPrefix
    have e : Measurable (fun p : Ω × ℤ => z p.1 (p.2-(k.val:ℤ))) :=
      measurable_from_prod_countable (fun l => zm (l-(k.val:ℤ)))
    exact e.comp (measurable_id.prodMk im)
  have em : Measurable (jointRatioExtract (n+1) t) :=
    (joint_ratio_extract_measurable (n+1)).comp (measurable_const.prodMk measurable_id)
  change μ.map (jointRatioExtract (n+1) t ∘ _) = _
  rw [← Measure.map_map em mm,joint_abt_actual_prefix_law μ z zm i im t tp ordered n law,
    joint_ratio_extract_density_map (n+1) t tp]



/-- Ratios of the actual descending points, with the original upper
endpoint used for the first coordinate. -/
def jointABTRatioSequence (x : ℕ → ℝ) (t : ℝ) : ℕ → ℝ
  | 0 => x 0/t
  | n+1 => x (n+1)/x n

theorem joint_ratio_extract_prefix (n : ℕ) (t : ℝ) (x : ℕ → ℝ) :
    jointRatioExtract n t (fun k => x k.val) =
      fun k => jointABTRatioSequence x t k.val := by
  induction n generalizing t x with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    funext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [jointRatioExtract,jointABTRatioSequence]
    · simp only [jointRatioExtract,Fin.cons_succ,Fin.tail_def,Fin.val_succ,Fin.val_zero]
      rw [ih (x 0) (fun n => x (n+1))]
      cases i with
      | mk i hi => cases i <;> rfl

/-- The actual gaps are the stick pieces at the complementary ratios.
This is a deterministic identity for the same descending point sequence. -/
theorem joint_abt_residual_actual_position (t : ℝ) (x : ℕ → ℝ)
    (tp : 0<t) (xp : ∀ i,0<x i) (n : ℕ) :
    jointStickResidual t (fun k => 1-jointABTRatioSequence x t k) (n+1)=x n := by
  induction n with
  | zero =>
    rw [joint_stick_residual_succ]
    simp only [jointStickResidual,range_zero,prod_empty,mul_one,jointABTRatioSequence,sub_sub_cancel]
    field_simp [tp.ne']
  | succ n ih =>
    rw [joint_stick_residual_succ,ih,jointABTRatioSequence,sub_sub_cancel]
    field_simp [(xp n).ne']

theorem joint_abt_piece_actual_gap (t : ℝ) (x : ℕ → ℝ)
    (tp : 0<t) (xp : ∀ i,0<x i) :
    jointStickPart t (fun k => 1-jointABTRatioSequence x t k) 0=t-x 0 ∧
    ∀ n : ℕ, jointStickPart t (fun k => 1-jointABTRatioSequence x t k) (n+1)=x n-x (n+1) := by
  constructor
  · simp only [jointStickPart,jointStickResidual,range_zero,prod_empty,mul_one,jointABTRatioSequence]
    field_simp [tp.ne']
  · intro n
    rw [jointStickPart,joint_abt_residual_actual_position t x tp xp n,jointABTRatioSequence]
    field_simp [(xp n).ne']




/-- Finite initial prefixes determine the full countable uniform-product
law, because every finite cylinder fits into one such prefix. -/
theorem joint_stick_infinite_eq_of_prefix (ν : Measure (ℕ → ℝ))
    (h : ∀ n : ℕ, ν.map (fun (u : ℕ → ℝ) (i : Fin n) => u i.val) =
      Measure.pi (fun _ : Fin n => jointStickUniform)) :
    ν=jointStickInfiniteLaw := by
  apply IsProjectiveLimit.unique ?_ (Measure.isProjectiveLimit_infinitePi _)
  intro I
  let n := I.sup id+1
  let pre (u : ℕ → ℝ) (i : Fin n) := u i.val
  have pm : Measurable pre := measurable_pi_iff.mpr (fun i => measurable_pi_apply i.val)
  let ext (u : Fin n → ℝ) (i : I) := u ⟨i.val,Nat.lt_succ_of_le (le_sup (f := id) i.property)⟩
  have em : Measurable ext := measurable_pi_iff.mpr (fun i => measurable_pi_apply _)
  calc
    _ = (ν.map pre).map ext := (Measure.map_map em pm).symm
    _ = (jointStickInfiniteLaw.map pre).map ext := by rw [h n, joint_stick_infinite_prefix n]
    _ = jointStickInfiniteLaw.map I.restrict := Measure.map_map em pm
    _ = _ := Measure.infinitePi_map_restrict _

/-- All ratios of the actual indexed chain below the cut have the
genuine infinite iid uniform product law. -/
theorem joint_abt_actual_ratios_infinite_iid {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (z : Ω → ℤ → ℝ) (zm : ∀ i, Measurable fun ω => z ω i)
    (i : Ω → ℤ) (im : Measurable i) (t : ℝ) (tp : 0<t)
    (ordered : ∀ᵐ ω ∂μ, StrictMono (z ω) ∧ z ω (i ω)<t ∧ t≤z ω (i ω+1))
    (law : ∀ n, Measure.sum (fun k : ℤ => Measure.map (fun ω => jointABTChainTuple (z ω) n k) μ) =
      volume.withDensity (jointABTConsecutiveDensity n)) :
    μ.map (fun ω => jointABTRatioSequence (fun k => z ω (i ω-(k:ℤ))) t) =
      jointStickInfiniteLaw := by
  let x (ω : Ω) (k : ℕ) := z ω (i ω-(k:ℤ))
  let r (ω : Ω) := jointABTRatioSequence (x ω) t
  have xm (k : ℕ) : Measurable (fun ω => x ω k) := by
    have e : Measurable (fun p : Ω × ℤ => z p.1 (p.2-(k:ℤ))) :=
      measurable_from_prod_countable (fun l => zm (l-(k:ℤ)))
    exact e.comp (measurable_id.prodMk im)
  have rm : Measurable r := by
    apply measurable_pi_iff.mpr
    intro k
    cases k with
    | zero => exact (xm 0).div measurable_const
    | succ k => exact (xm (k+1)).div (xm k)
  change μ.map r=_
  apply joint_stick_infinite_eq_of_prefix
  intro n
  let pre (u : ℕ → ℝ) (k : Fin n) := u k.val
  have pm : Measurable pre := measurable_pi_iff.mpr (fun k => measurable_pi_apply k.val)
  change (μ.map r).map pre = _
  rw [Measure.map_map pm rm]
  have mass : μ Set.univ=1 := by
    let R (ω : Ω) := jointRatioExtract 1 t (jointABTDescendingPrefix (z ω) (i ω) 1)
    have Rm : Measurable R := (joint_ratio_extract_measurable 1).comp (measurable_const.prodMk
      (measurable_pi_iff.mpr (fun k => xm k.val)))
    have eq : μ.map R Set.univ = (Measure.pi (fun _ : Fin 1 => jointStickUniform)) Set.univ :=
      congrArg (fun m : Measure (Fin 1 → ℝ) => m Set.univ)
        (joint_abt_actual_prefix_ratios_iid μ z zm i im t tp ordered 0 (law 0))
    rw [Measure.map_apply Rm MeasurableSet.univ,Set.preimage_univ] at eq
    exact eq.trans measure_univ
  cases n with
  | zero =>
    apply Measure.ext
    intro s _
    have ss : s=∅ ∨ s=Set.univ := by
      by_cases sh : s.Nonempty
      · obtain ⟨p,hp⟩ := sh
        exact Or.inr (Set.eq_univ_of_forall (fun q => (Subsingleton.elim p q) ▸ hp))
      · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp sh)
    rcases ss with rfl | rfl
    · simp
    · rw [Measure.map_apply (pm.comp rm) MeasurableSet.univ,Set.preimage_univ,mass,measure_univ]
  | succ n =>
    have eq : pre ∘ r = fun ω => jointRatioExtract (n+1) t
        (jointABTDescendingPrefix (z ω) (i ω) (n+1)) := by
      funext ω
      exact (joint_ratio_extract_prefix (n+1) t (x ω)).symm
    rw [eq]
    exact joint_abt_actual_prefix_ratios_iid μ z zm i im t tp ordered n (law n)

/-- A measurable strict-cut index, using a default only on paths
without a unique crossing. -/
def jointABTStrictCut (z : ℤ → ℝ) (t : ℝ) : ℤ := by
  classical
  exact if h : ∃! i : ℤ, z i<t ∧ t≤z (i+1) then h.choose else 0

theorem joint_abt_strict_cut_measurable {Ω : Type*} [MeasurableSpace Ω]
    (z : Ω → ℤ → ℝ) (zm : ∀ i, Measurable (fun ω => z ω i)) (t : ℝ) :
    Measurable (fun ω => jointABTStrictCut (z ω) t) := by
  classical
  let P (ω : Ω) (i : ℤ) := z ω i<t ∧ t≤z ω (i+1)
  let U (ω : Ω) (i : ℤ) := P ω i ∧ ∀ j, P ω j → j=i
  have pm (i : ℤ) : MeasurableSet {ω | P ω i} :=
    (measurableSet_lt (zm i) measurable_const).inter
      (measurableSet_le measurable_const (zm (i+1)))
  have um (i : ℤ) : MeasurableSet {ω | U ω i} := by
    have eq : {ω | U ω i} = {ω | P ω i} ∩ ⋂ j : ℤ, {ω | P ω j → j=i} := by
      ext ω
      simp [U]
    rw [eq]
    refine (pm i).inter (MeasurableSet.iInter (fun j => ?_))
    by_cases h : j=i
    · simp [h]
    · simpa only [h,imp_false] using (pm j).compl
  have E : MeasurableSet {ω | ∃ i, U ω i} := by
    rw [show {ω | ∃ i, U ω i} = ⋃ i : ℤ, {ω | U ω i} by ext ω; simp]
    exact MeasurableSet.iUnion um
  apply measurable_to_countable'
  intro i
  have eq : {ω | jointABTStrictCut (z ω) t=i} =
      {ω | U ω i} ∪ ({ω | ∃ j, U ω j}ᶜ ∩ {ω | (0:ℤ)=i}) := by
    ext ω
    simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_inter_iff,Set.mem_compl_iff]
    unfold jointABTStrictCut
    change (if h : ∃ j, U ω j then h.choose else 0)=i ↔
      U ω i ∨ (¬ ∃ j, U ω j) ∧ (0:ℤ)=i
    split_ifs with h
    · simp only [h,not_true_eq_false,false_and,or_false]
      constructor
      · intro eq
        rw [← eq]
        exact h.choose_spec
      · intro ui
        exact ui.2 _ h.choose_spec.1
    · have h' : ¬U ω i := fun hi => h ⟨i,hi⟩
      simp [h,h']
  change MeasurableSet {ω | jointABTStrictCut (z ω) t=i}
  rw [eq]
  apply (um i).union
  exact E.compl.inter (by by_cases hi : (0:ℤ)=i <;> simp [hi])

theorem joint_abt_strict_cut_spec (z : ℤ → ℝ) (mono : StrictMono z) (t : ℝ)
    (low : ∃ i, z i<t) (high : ∃ i, t≤z i) :
    z (jointABTStrictCut z t)<t ∧ t≤z (jointABTStrictCut z t+1) := by
  classical
  have h := joint_abt_strict_chain_cut z mono t low high
  simp only [jointABTStrictCut,dif_pos h]
  exact h.choose_spec.1



end
end Erdos708
