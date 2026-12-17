import Erdos708.JointABTPlanarConfiguration
import Mathlib.MeasureTheory.Integral.Prod

namespace Erdos708
open MeasureTheory Set Finset Filter
open scoped ENNReal
noncomputable section

theorem abt_infinitePi_update_preserving {ι X : Type*} [DecidableEq ι]
    [MeasurableSpace X] (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] (k : ι) :
    MeasurePreserving (fun p : X × (ι → X) => Function.update p.2 k p.1)
      ((μ k).prod (Measure.infinitePi μ)) (Measure.infinitePi μ) := by
  let f (p : X × (ι → X)) := Function.update p.2 k p.1
  have fm : Measurable f := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i=k
    · subst i
      simpa [f] using (measurable_fst : Measurable (Prod.fst : X × (ι → X) → X))
    · simpa [f,Function.update_of_ne h] using (measurable_pi_apply i).comp
        (measurable_snd : Measurable (Prod.snd : X × (ι → X) → (ι → X)))
  refine ⟨fm,Measure.eq_infinitePi μ ?_⟩
  intro s t ht
  classical
  rw [Measure.map_apply fm (MeasurableSet.pi s.countable_toSet ht)]
  by_cases hk : k ∈ s
  · have pre : f ⁻¹' Set.pi (s : Set ι) t = t k ×ˢ Set.pi (s.erase k : Set ι) t := by
      ext p
      change (∀ i ∈ s, Function.update p.2 k p.1 i ∈ t i) ↔
        p.1 ∈ t k ∧ ∀ i ∈ s.erase k, p.2 i ∈ t i
      constructor
      · intro h
        refine ⟨by simpa using h k hk,?_⟩
        intro i hi
        simpa [Function.update_of_ne (ne_of_mem_erase hi)] using h i (mem_of_mem_erase hi)
      · rintro ⟨h₁,h₂⟩ i hi
        by_cases h : i=k
        · subst i; simpa using h₁
        · simpa [Function.update_of_ne h] using h₂ i (mem_erase.mpr ⟨h,hi⟩)
    rw [pre,Measure.prod_prod,Measure.infinitePi_pi μ (fun i hi => ht i (mem_of_mem_erase hi))]
    exact mul_prod_erase s (fun i => (μ i) (t i)) hk
  · have pre : f ⁻¹' Set.pi (s : Set ι) t = Set.univ ×ˢ Set.pi (s : Set ι) t := by
      ext p
      change (∀ i ∈ s, Function.update p.2 k p.1 i ∈ t i) ↔
        p.1 ∈ Set.univ ∧ ∀ i ∈ s, p.2 i ∈ t i
      have hh (i : ι) (hi : i ∈ s) : i ≠ k := fun he => hk (he ▸ hi)
      simp only [Set.mem_univ,true_and]
      exact forall_congr' (fun i => forall_congr' (fun hi => by rw [Function.update_of_ne (hh i hi)]))
    rw [pre,Measure.prod_prod,measure_univ,one_mul,Measure.infinitePi_pi μ ht]


def abtGlobalDeleteSum {ι X : Type*} [DecidableEq ι] (k : ι)
    (F : X × (ι → ABTChart X) → ℝ≥0∞) (q : ι → ABTChart X) : ℝ≥0∞ :=
  abtChartDeleteSum (fun p => F (p.1,Function.update q k p.2)) (q k)

theorem abt_global_mecke_one_bin {ι X : Type*} [DecidableEq ι]
    [MeasurableSpace X] (r : ι → NNReal) (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (k : ι) (F : X × (ι → ABTChart X) → ℝ≥0∞)
    (hF : Measurable F) (hdelete : Measurable (abtGlobalDeleteSum k F)) :
    let ν := Measure.infinitePi (fun i => abtFinitePoissonChart (r i) (μ i))
    (∫⁻ q, abtGlobalDeleteSum k F q ∂ν) =
      (r k:ℝ≥0∞)*(∫⁻ x, ∫⁻ q, F (x,q) ∂ν ∂μ k) := by
  intro ν
  let m := fun i => abtFinitePoissonChart (r i) (μ i)
  let upd (p : ABTChart X × (ι → ABTChart X)) := Function.update p.2 k p.1
  have pres : MeasurePreserving upd ((m k).prod ν) ν := abt_infinitePi_update_preserving m k
  let G (q : ι → ABTChart X) (p : X × ABTChart X) := F (p.1,upd (p.2,q))
  have gmeas (q : ι → ABTChart X) : Measurable (G q) := hF.comp
    (measurable_fst.prodMk (pres.measurable.comp (measurable_snd.prodMk measurable_const)))
  have dh (q : ι → ABTChart X) (z : ABTChart X) :
      abtGlobalDeleteSum k F (upd (z,q)) = abtChartDeleteSum (G q) z := by
    unfold abtGlobalDeleteSum upd G
    simp [Function.update_idem,upd]
  let J (p : X × (ι → ABTChart X)) := ∫⁻ z, F (p.1,upd (z,p.2)) ∂m k
  have mJ : Measurable J := by
    have H : Measurable (fun p : (X × (ι → ABTChart X)) × ABTChart X =>
        F (p.1.1,upd (p.2,p.1.2))) :=
      hF.comp ((measurable_fst.comp measurable_fst).prodMk
        (pres.measurable.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))
    exact H.lintegral_prod_right' 
  calc
    _ = ∫⁻ p, abtGlobalDeleteSum k F (upd p) ∂(m k).prod ν :=
      (pres.lintegral_comp hdelete).symm
    _ = ∫⁻ q, ∫⁻ z, abtChartDeleteSum (G q) z ∂m k ∂ν := by
      refine (lintegral_prod_symm _ (hdelete.comp pres.measurable).aemeasurable).trans ?_
      apply lintegral_congr
      intro q
      exact lintegral_congr (dh q)
    _ = ∫⁻ q, (r k:ℝ≥0∞)*(∫⁻ x, J (x,q) ∂μ k) ∂ν := by
      apply lintegral_congr
      intro q
      exact abt_finite_poisson_chart_mecke (r k) (μ k) (G q) (gmeas q)
    _ = (r k:ℝ≥0∞)*(∫⁻ x, ∫⁻ q, J (x,q) ∂ν ∂μ k) := by
      have hh := lintegral_prod_symm J (μ := μ k) (ν := ν) mJ.aemeasurable
      have hh' := lintegral_prod J (μ := μ k) (ν := ν) mJ.aemeasurable
      have H := lintegral_const_mul' (μ := ν) (r k:ℝ≥0∞)
        (fun q => ∫⁻ x, J (x,q) ∂μ k) ENNReal.coe_ne_top
      exact H.trans (congrArg (fun a => (r k:ℝ≥0∞)*a) (hh.symm.trans hh'))
    _ = _ := by
      congr 1
      apply lintegral_congr
      intro x
      have h := hF.comp (measurable_const.prodMk measurable_id : Measurable (fun q : ι → ABTChart X => (x,q)))
      exact (lintegral_prod_symm _ (h.comp pres.measurable).aemeasurable).symm.trans
        (pres.lintegral_comp h)


def abtChartFixed {X : Type*} [Inhabited X] (n : ℕ) (z : ABTChart X) : Fin n → X :=
  if h : z.1=n then fun i => z.2 (Fin.cast h.symm i) else fun _ => default

theorem abt_chart_fixed_measurable {X : Type*} [Inhabited X] [MeasurableSpace X] (n : ℕ) :
    Measurable (abtChartFixed (X:=X) n) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro j
  change MeasurableSet ((fun x : Fin j → X => abtChartFixed n ⟨j,x⟩) ⁻¹' S)
  by_cases h : j=n
  · subst j
    simpa [abtChartFixed] using hS
  · simpa [abtChartFixed,h] using (measurable_const (a:=fun _ : Fin n => (default : X)) hS :
      MeasurableSet ((fun _ : Fin j → X => fun _ : Fin n => default) ⁻¹' S))

theorem abt_chart_length_measurable {X : Type*} [MeasurableSpace X] :
    Measurable (fun z : ABTChart X => z.1) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  exact (measurable_const (a:=n) hS : MeasurableSet ((fun _ : Fin n → X => n) ⁻¹' S))

theorem abt_global_delete_measurable {ι X : Type*} [DecidableEq ι] [Inhabited X]
    [MeasurableSpace X] (k : ι) (F : X × (ι → ABTChart X) → ℝ≥0∞)
    (hF : Measurable F) : Measurable (abtGlobalDeleteSum k F) := by
  classical
  let Q := ι → ABTChart X
  let B (n : ℕ) (q : Q) : ℝ≥0∞ :=
    match n with
    | 0 => 0
    | j+1 => ∑ i : Fin (j+1), F ((abtChartFixed (j+1) (q k)) i,
      Function.update q k ⟨j,fun a => (abtChartFixed (j+1) (q k)) (i.succAbove a)⟩)
  have updateM : Measurable (fun p : ABTChart X × Q => Function.update p.2 k p.1) := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i=k
    · subst i
      simpa using (measurable_fst : Measurable (Prod.fst : ABTChart X × Q → ABTChart X))
    · simpa [Function.update_of_ne h] using (measurable_pi_apply i).comp
        (measurable_snd : Measurable (Prod.snd : ABTChart X × Q → Q))
  have BM (n : ℕ) : Measurable (B n) := by
    cases n with
    | zero => exact measurable_const
    | succ j =>
      apply Finset.measurable_sum
      intro i _
      have m : Measurable (fun q : Q => abtChartFixed (j+1) (q k)) := (abt_chart_fixed_measurable (X:=X) (j+1)).comp (measurable_pi_apply k)
      have vi : Measurable (fun q : Q => (abtChartFixed (j+1) (q k)) i) :=
        (measurable_pi_apply i).comp m
      have del : Measurable (fun q : Q => (⟨j,fun a =>
          (abtChartFixed (j+1) (q k)) (i.succAbove a)⟩ : ABTChart X)) :=
        (abt_chart_mk_measurable j).comp (measurable_pi_lambda _ fun a =>
          (measurable_pi_apply (i.succAbove a)).comp m)
      exact hF.comp (vi.prodMk (updateM.comp (del.prodMk measurable_id)))
  let A (n : ℕ) (q : Q) := if (q k).1=n then B n q else 0
  have AM (n : ℕ) : Measurable (A n) :=
    Measurable.ite ((abt_chart_length_measurable.comp (measurable_pi_apply k))
      (measurableSet_singleton n)) (BM n) measurable_const
  have eq (q : Q) : abtGlobalDeleteSum k F q = ∑' n, A n q := by
    rw [tsum_eq_single (q k).1]
    · dsimp [A]
      rw [if_pos rfl]
      unfold abtGlobalDeleteSum
      generalize hq : q k = z
      rcases z with ⟨n,z⟩
      cases n with
      | zero => rfl
      | succ n =>
        have hfix : abtChartFixed (n+1) (q k) = z := by rw [hq]; simp [abtChartFixed]
        simp [B,abtChartDeleteSum,hfix]
    · intro n hn
      simp [A,Ne.symm hn]
  rw [show abtGlobalDeleteSum k F = (fun q => ∑' n, A n q) from funext eq]
  exact Measurable.ennreal_tsum AM


theorem abt_global_mecke {ι X : Type*} [Countable ι] [DecidableEq ι] [Inhabited X]
    [MeasurableSpace X] (r : ι → NNReal) (μ : ι → Measure X)
    [∀ i, IsProbabilityMeasure (μ i)] (F : X × (ι → ABTChart X) → ℝ≥0∞)
    (hF : Measurable F) :
    let ν := Measure.infinitePi (fun i => abtFinitePoissonChart (r i) (μ i))
    let intensity := Measure.sum (fun i => (r i:ℝ≥0∞) • μ i)
    (∫⁻ q, ∑' k, abtGlobalDeleteSum k F q ∂ν) =
      ∫⁻ x, ∫⁻ q, F (x,q) ∂ν ∂intensity := by
  intro ν intensity
  have hm (k : ι) := abt_global_delete_measurable k F hF
  rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
  change _ = ∫⁻ x, ∫⁻ q, F (x,q) ∂ν ∂Measure.sum (fun i => (r i:ℝ≥0∞) • μ i)
  rw [lintegral_sum_measure]
  congr 1
  funext k
  rw [lintegral_smul_measure,smul_eq_mul]
  exact abt_global_mecke_one_bin r μ k F hF (hm k)

theorem joint_abt_global_mecke
    (F : (ℝ×ℝ) × JointABTPlanarConfiguration → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q, ∑' k : ℤ, abtGlobalDeleteSum k F q ∂jointABTPlanarLaw) =
      ∫⁻ x, ∫⁻ q, F (x,q) ∂jointABTPlanarLaw ∂jointABTPlanarTail 0 := by
  let r : NNReal := Real.toNNReal (Real.log 2)
  have he (k : ℤ) : (r:ℝ≥0∞) • jointABTPlanarChartMeasure k =
      (jointABTPlanarTail 0).restrict (jointABTDyadicPlane k) := by
    unfold jointABTPlanarChartMeasure
    rw [smul_smul]
    rw [show (r:ℝ≥0∞) = ENNReal.ofReal (Real.log 2) from rfl]
    rw [ENNReal.mul_inv_cancel,one_smul]
    · exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num)))
    · exact ENNReal.ofReal_ne_top
  have H := abt_global_mecke (fun _ : ℤ => r) jointABTPlanarChartMeasure F hF
  change _ = ∫⁻ x, ∫⁻ q, F (x,q) ∂jointABTPlanarLaw
    ∂Measure.sum (fun i => (r:ℝ≥0∞) • jointABTPlanarChartMeasure i) at H
  simp_rw [he] at H
  rw [joint_abt_planar_intensity_sum] at H
  exact H


theorem abt_global_delete_family_measurable {ι X Y : Type*} [DecidableEq ι] [Inhabited X]
    [MeasurableSpace X] [MeasurableSpace Y] (k : ι)
    (F : Y × (X × (ι → ABTChart X)) → ℝ≥0∞)
    (hF : Measurable F) : Measurable (fun p : Y × (ι → ABTChart X) => abtGlobalDeleteSum k (fun u => F (p.1,u)) p.2) := by
  classical
  let Q := ι → ABTChart X
  let B (n : ℕ) (p : Y × Q) : ℝ≥0∞ :=
    match n with
    | 0 => 0
    | j+1 => ∑ i : Fin (j+1), F (p.1, ((abtChartFixed (j+1) (p.2 k)) i,
      Function.update p.2 k ⟨j,fun a => (abtChartFixed (j+1) (p.2 k)) (i.succAbove a)⟩))
  have updateM : Measurable (fun p : ABTChart X × Q => Function.update p.2 k p.1) := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i=k
    · subst i
      simpa using (measurable_fst : Measurable (Prod.fst : ABTChart X × Q → ABTChart X))
    · simpa [Function.update_of_ne h] using (measurable_pi_apply i).comp
        (measurable_snd : Measurable (Prod.snd : ABTChart X × Q → Q))
  have BM (n : ℕ) : Measurable (B n) := by
    cases n with
    | zero => exact measurable_const
    | succ j =>
      apply Finset.measurable_sum
      intro i _
      have m : Measurable (fun q : Q => abtChartFixed (j+1) (q k)) := (abt_chart_fixed_measurable (X:=X) (j+1)).comp (measurable_pi_apply k)
      have vi : Measurable (fun q : Q => (abtChartFixed (j+1) (q k)) i) :=
        (measurable_pi_apply i).comp m
      have del : Measurable (fun q : Q => (⟨j,fun a =>
          (abtChartFixed (j+1) (q k)) (i.succAbove a)⟩ : ABTChart X)) :=
        (abt_chart_mk_measurable j).comp (measurable_pi_lambda _ fun a =>
          (measurable_pi_apply (i.succAbove a)).comp m)
      exact hF.comp (measurable_fst.prodMk ((vi.prodMk (updateM.comp (del.prodMk measurable_id))).comp measurable_snd))
  let A (n : ℕ) (p : Y × Q) := if (p.2 k).1=n then B n p else 0
  have AM (n : ℕ) : Measurable (A n) := by
    have H : Measurable (fun p : Y × Q => (p.2 k).1) :=
      abt_chart_length_measurable.comp ((measurable_pi_apply k).comp measurable_snd)
    exact Measurable.ite (H (measurableSet_singleton n)) (BM n) measurable_const
  have eq (p : Y × Q) : abtGlobalDeleteSum k (fun u => F (p.1,u)) p.2 = ∑' n, A n p := by
    rw [tsum_eq_single (p.2 k).1]
    · dsimp [A]
      rw [if_pos rfl]
      unfold abtGlobalDeleteSum
      generalize hq : p.2 k = z
      rcases z with ⟨n,z⟩
      cases n with
      | zero => rfl
      | succ n =>
        have hfix : abtChartFixed (n+1) (p.2 k) = z := by rw [hq]; simp [abtChartFixed]
        simp [B,abtChartDeleteSum,hfix]
    · intro n hn
      simp [A,Ne.symm hn]
  rw [show (fun p : Y × Q => abtGlobalDeleteSum k (fun u => F (p.1,u)) p.2) =
    (fun p => ∑' n, A n p) from funext eq]
  exact Measurable.ennreal_tsum AM


def abtOrderedDelete {ι X : Type*} [DecidableEq ι] :
    (n : ℕ) → ((Fin n → X) × (ι → ABTChart X) → ℝ≥0∞) → (ι → ABTChart X) → ℝ≥0∞
  | 0,F,q => F (Fin.elim0,q)
  | n+1,F,q => ∑' k : ι, abtGlobalDeleteSum k
      (fun p => abtOrderedDelete n (fun u => F (Fin.cons p.1 u.1,u.2)) p.2) q

private theorem abt_fin_cons_measurable {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable (fun p : X × (Fin n → X) => (Fin.cons p.1 p.2 : Fin (n+1) → X)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa only [Fin.cons_zero] using (measurable_fst : Measurable
      (Prod.fst : X × (Fin n → X) → X))
  · simpa only [Fin.cons_succ] using (measurable_pi_apply j).comp
      (measurable_snd : Measurable (Prod.snd : X × (Fin n → X) → (Fin n → X)))

theorem abt_ordered_delete_family_measurable {ι : Type u_1} {X : Type u_2} [Countable ι] [DecidableEq ι]
    [Inhabited X] [MeasurableSpace X] (n : ℕ) :
    ∀ {Y : Type (max u_1 u_2)} [MeasurableSpace Y]
      (F : Y × ((Fin n → X) × (ι → ABTChart X)) → ℝ≥0∞), Measurable F →
      Measurable (fun p : Y × (ι → ABTChart X) =>
        abtOrderedDelete n (fun q => F (p.1,q)) p.2) := by
  induction n with
  | zero =>
    intro Y _ F hF
    exact hF.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  | succ n ih =>
    intro Y _ F hF
    let G (p : (Y × X) × ((Fin n → X) × (ι → ABTChart X))) :=
      F (p.1.1,(Fin.cons p.1.2 p.2.1,p.2.2))
    have GM : Measurable G := hF.comp
      ((measurable_fst.comp measurable_fst).prodMk
        (((abt_fin_cons_measurable n).comp
          ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd))).prodMk
          (measurable_snd.comp measurable_snd)))
    have hh := ih G GM
    let H (p : Y × (X × (ι → ABTChart X))) :=
      abtOrderedDelete n (fun q => G ((p.1,p.2.1),q)) p.2.2
    have HM : Measurable H := hh.comp ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk
      (measurable_snd.comp measurable_snd))
    exact Measurable.ennreal_tsum (fun k : ι => abt_global_delete_family_measurable k H HM)


theorem abt_ordered_delete_measurable {ι : Type u_1} {X : Type u_2}
    [Countable ι] [DecidableEq ι] [Inhabited X] [MeasurableSpace X] (n : ℕ)
    (F : (Fin n → X) × (ι → ABTChart X) → ℝ≥0∞) (hf : Measurable F) :
    Measurable (abtOrderedDelete n F) :=
  (abt_ordered_delete_family_measurable n
    (fun p : (ι → ABTChart X) × ((Fin n → X) × (ι → ABTChart X)) => F p.2)
    (hf.comp measurable_snd)).comp (measurable_id.prodMk measurable_id)

def abtOrderedIntensityIntegral {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q]
    (η : Measure X) (ν : Measure Q) :
    (n : ℕ) → ((Fin n → X) × Q → ℝ≥0∞) → ℝ≥0∞
  | 0,F => ∫⁻ q, F (Fin.elim0,q) ∂ν
  | n+1,F => ∫⁻ x, abtOrderedIntensityIntegral η ν n
      (fun p => F (Fin.cons x p.1,p.2)) ∂η

theorem joint_abt_ordered_global_mecke (n : ℕ)
    (F : (Fin n → ℝ×ℝ) × JointABTPlanarConfiguration → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q, abtOrderedDelete n F q ∂jointABTPlanarLaw) =
      abtOrderedIntensityIntegral (jointABTPlanarTail 0) jointABTPlanarLaw n F := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let G (p : (ℝ×ℝ) × ((Fin n → ℝ×ℝ) × JointABTPlanarConfiguration)) :=
      F (Fin.cons p.1 p.2.1,p.2.2)
    have GM : Measurable G := hF.comp
      (((abt_fin_cons_measurable n).comp (measurable_fst.prodMk
        (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd))
    have hm := abt_ordered_delete_family_measurable n G GM
    change (∫⁻ q, ∑' k : ℤ, abtGlobalDeleteSum k
      (fun p => abtOrderedDelete n (fun u => G (p.1,u)) p.2) q ∂jointABTPlanarLaw) = _
    rw [joint_abt_global_mecke _ hm]
    apply lintegral_congr
    intro x
    exact ih _ (GM.comp (measurable_const.prodMk measurable_id))


theorem abt_ordered_intensity_product {X Q : Type*} [MeasurableSpace X] [MeasurableSpace Q]
    (η : Measure X) [SigmaFinite η] (ν : Measure Q) [SFinite ν] (n : ℕ)
    (F : (Fin n → X) × Q → ℝ≥0∞) (hf : Measurable F) :
    abtOrderedIntensityIntegral η ν n F =
      ∫⁻ z : Fin n → X, ∫⁻ q, F (z,q) ∂ν ∂Measure.pi (fun _ : Fin n => η) := by
  induction n with
  | zero =>
    change (∫⁻ q, F (Fin.elim0,q) ∂ν) = _
    have eq (z : Fin 0 → X) : z = Fin.elim0 := Subsingleton.elim _ _
    simp_rw [eq]
    simp [Measure.pi_univ]
  | succ n ih =>
    let G (p : X × (Fin n → X)) := ∫⁻ q, F (Fin.cons p.1 p.2,q) ∂ν
    have H : Measurable (fun p : (X × (Fin n → X)) × Q => F (Fin.cons p.1.1 p.1.2,p.2)) :=
      hf.comp (((abt_fin_cons_measurable n).comp measurable_fst).prodMk measurable_snd)
    have GM : Measurable G := H.lintegral_prod_right'
    have h (x : X) : Measurable (fun p : (Fin n → X) × Q => F (Fin.cons x p.1,p.2)) :=
      H.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
    have ev := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => η) 0).lintegral_comp GM
    have eq (z : Fin (n+1) → X) : (∫⁻ q, F (z,q) ∂ν) = G (e z) := by
      have hη : Fin.cons (e z).1 (e z).2 = z := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · rfl
        · simp [e,MeasurableEquiv.piFinSuccAbove,Fin.zero_succAbove] <;> rfl
      change _ = ∫⁻ q, F (Fin.cons (e z).1 (e z).2,q) ∂ν
      rw [hη]
    simp_rw [eq]
    rw [ev,lintegral_prod _ GM.aemeasurable]
    change (∫⁻ x, abtOrderedIntensityIntegral η ν n (fun p => F (Fin.cons x p.1,p.2)) ∂η) = _
    apply lintegral_congr
    intro x
    exact ih _ (h x)

theorem joint_abt_ordered_global_mecke_product (n : ℕ)
    (F : (Fin n → ℝ×ℝ) × JointABTPlanarConfiguration → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ q, abtOrderedDelete n F q ∂jointABTPlanarLaw) =
      ∫⁻ z, ∫⁻ q, F (z,q) ∂jointABTPlanarLaw
        ∂Measure.pi (fun _ : Fin n => jointABTPlanarTail 0) := by
  letI : SigmaFinite (jointABTPlanarTail 0) := by unfold jointABTPlanarTail; infer_instance
  exact (joint_abt_ordered_global_mecke n F hF).trans
    (abt_ordered_intensity_product _ _ n F hF)

end
end Erdos708
