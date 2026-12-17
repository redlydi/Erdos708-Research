import Mathlib.Probability.Distributions.Poisson
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod

namespace Erdos708
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

abbrev ABTChart (X : Type*) := Σ n : ℕ, Fin n → X

theorem abt_chart_mk_measurable {X : Type*} [MeasurableSpace X] (n : ℕ) :
    Measurable (Sigma.mk (β := fun n : ℕ => Fin n → X) n : (Fin n → X) → ABTChart X) :=
  Measurable.of_le_map (iInf_le _ n)

def abtFinitePoissonChart {X : Type*} [MeasurableSpace X] (r : NNReal) (μ : Measure X) :
    Measure (ABTChart X) :=
  Measure.sum (fun n : ℕ => poissonMeasure r {n} •
      (Measure.pi (fun _ : Fin n => μ)).map (Sigma.mk (β := fun n : ℕ => Fin n → X) n))

theorem abt_finite_poisson_chart_apply {X : Type*} [MeasurableSpace X]
    (r : NNReal) (μ : Measure X) (S : Set (ABTChart X)) (hS : MeasurableSet S) :
    abtFinitePoissonChart r μ S =
      ∑' n : ℕ, poissonMeasure r {n} * Measure.pi (fun _ : Fin n => μ) (Sigma.mk (β := fun n : ℕ => Fin n → X) n ⁻¹' S) := by
  rw [abtFinitePoissonChart, Measure.sum_apply _ hS]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.map_apply (abt_chart_mk_measurable _) hS]

instance abt_finite_poisson_chart_probability {X : Type*} [MeasurableSpace X]
    (r : NNReal) (μ : Measure X) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (abtFinitePoissonChart r μ) := by
  constructor
  rw [abt_finite_poisson_chart_apply _ _ _ MeasurableSet.univ]
  simp only [preimage_univ, Measure.pi_univ, measure_univ, Finset.prod_const_one, mul_one]
  rw [poissonMeasure]
  simp_rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  exact (poissonPMF r).tsum_coe

def abtChartAllIn {X : Type*} (S : Set X) : Set (ABTChart X) :=
  {z | ∀ i, z.2 i ∈ S}

theorem abt_chart_allin_preimage {X : Type*} (S : Set X) (n : ℕ) :
    Sigma.mk (β := fun n : ℕ => Fin n → X) n ⁻¹' abtChartAllIn S =
      Set.univ.pi (fun _ : Fin n => S) := by
  ext z
  exact Set.mem_univ_pi.symm

theorem abt_chart_allin_measurable {X : Type*} [MeasurableSpace X] {S : Set X}
    (hS : MeasurableSet S) : MeasurableSet (abtChartAllIn S) := by
  change @MeasurableSet (Sigma fun n : ℕ => Fin n → X) (⨅ n, MeasurableSpace.map (Sigma.mk (β := fun n : ℕ => Fin n → X) n) inferInstance) _
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  change MeasurableSet (Sigma.mk (β := fun n : ℕ => Fin n → X) n ⁻¹' abtChartAllIn S)
  rw [abt_chart_allin_preimage]
  exact MeasurableSet.pi Set.countable_univ (fun _ _ => hS)

theorem abt_finite_poisson_chart_allin {X : Type*} [MeasurableSpace X]
    (r : NNReal) (μ : Measure X) [IsProbabilityMeasure μ]
    {S : Set X} (hS : MeasurableSet S) :
    abtFinitePoissonChart r μ (abtChartAllIn S) =
      ∑' n : ℕ, poissonMeasure r {n} * (μ S)^n := by
  rw [abt_finite_poisson_chart_apply _ _ _ (abt_chart_allin_measurable hS)]
  congr 1
  funext n
  rw [abt_chart_allin_preimage, Measure.pi_pi]
  simp


theorem abt_finite_poisson_chart_void {X : Type*} [MeasurableSpace X]
    (r : NNReal) (μ : Measure X) [IsProbabilityMeasure μ]
    {S : Set X} (hS : MeasurableSet S) :
    abtFinitePoissonChart r μ (abtChartAllIn Sᶜ) =
      ENNReal.ofReal (Real.exp (-(r:ℝ)*(μ S).toReal)) := by
  let p := (μ Sᶜ).toReal
  let t := (r:ℝ)*p
  have pn : 0 ≤ p := ENNReal.toReal_nonneg
  have tn : 0 ≤ t := mul_nonneg r.coe_nonneg pn
  have hfinite : μ Sᶜ ≠ ⊤ := measure_ne_top μ _
  have ps : p = 1-(μ S).toReal := by
    dsimp [p]
    rw [measure_compl hS (measure_ne_top μ _), measure_univ,
      ENNReal.toReal_sub_of_le (prob_le_one : μ S ≤ 1) ENNReal.one_ne_top, ENNReal.toReal_one]
  rw [abt_finite_poisson_chart_allin r μ hS.compl]
  have eq (n : ℕ) :
      poissonMeasure r {n} * μ Sᶜ ^ n =
        ENNReal.ofReal (Real.exp (-(r:ℝ))*(t^n/(n.factorial:ℝ))) := by
    rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change ENNReal.ofReal (Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)) * μ Sᶜ ^ n = _
    rw [← ENNReal.ofReal_toReal hfinite, ← ENNReal.ofReal_pow pn, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [t,p]
    rw [mul_pow]
    ring
  simp_rw [eq]
  have ex := (NormedSpace.expSeries_div_hasSum_exp ℝ t).mul_left (Real.exp (-(r:ℝ)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ex.summable, ex.tsum_eq,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  congr 2
  dsimp [t]
  rw [ps]
  ring


theorem abt_poisson_first_moment (r : NNReal) :
    (∑' n : ℕ, poissonMeasure r {n}*(n:ℝ≥0∞)) = (r:ℝ≥0∞) := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have h (n : ℕ) :
      poissonMeasure r {n+1} * ((n+1:ℕ):ℝ≥0∞) = poissonMeasure r {n} * (r:ℝ≥0∞) := by
    simp only [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change ENNReal.ofReal (poissonPMFReal r (n+1)) * ((n+1:ℕ):ℝ≥0∞) =
      ENNReal.ofReal (poissonPMFReal r n) * (r:ℝ≥0∞)
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul poissonPMFReal_nonneg, ← ENNReal.ofReal_mul poissonPMFReal_nonneg]
    congr 1
    unfold poissonPMFReal
    rw [pow_succ,Nat.factorial_succ]
    push_cast
    field_simp
    ring
  simp_rw [h]
  rw [ENNReal.tsum_mul_right]
  simp_rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  rw [(poissonPMF r).tsum_coe,one_mul]

theorem abt_chart_eval_preserving {X : Type*} [MeasurableSpace X] (n : ℕ)
    (μ : Measure X) [IsProbabilityMeasure μ] (i : Fin n) :
    MeasurePreserving (fun z : Fin n → X => z i)
      (Measure.pi (fun _ : Fin n => μ)) μ := by
  classical
  refine ⟨measurable_pi_apply i,?_⟩
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS]
  change Measure.pi (fun _ : Fin n => μ) (Function.eval i ⁻¹' S) = _
  rw [← Set.univ_pi_update_univ, Measure.pi_pi]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have he : (∏ k ∈ Finset.univ.erase i, μ (Function.update (fun _ : Fin n => (Set.univ : Set X)) i S k)) = 1 :=
    Finset.prod_eq_one (fun k hk => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hk)])
  simp [he]

theorem abt_finite_poisson_chart_campbell {X : Type*} [MeasurableSpace X]
    (r : NNReal) (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z : ABTChart X, ∑ i, f (z.2 i) ∂abtFinitePoissonChart r μ) =
      (r:ℝ≥0∞)*∫⁻ x, f x ∂μ := by
  classical
  have hm : Measurable (fun z : ABTChart X => ∑ i, f (z.2 i)) := by
    intro S hS
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet ((fun x : Fin n → X => ∑ i, f (x i)) ⁻¹' S)
    exact (Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)) hS
  rw [abtFinitePoissonChart,lintegral_sum_measure]
  have hh (n : ℕ) : (∫⁻ z : ABTChart X, ∑ i, f (z.2 i) ∂
      poissonMeasure r {n} • (Measure.pi (fun _ : Fin n => μ)).map
        (Sigma.mk (β := fun n : ℕ => Fin n → X) n)) =
      (poissonMeasure r {n} * (n:ℝ≥0∞))*(∫⁻ x, f x ∂μ) := by
    rw [lintegral_smul_measure,lintegral_map hm (abt_chart_mk_measurable n)]
    change poissonMeasure r {n} * (∫⁻ z : Fin n → X, ∑ i, f (z i)
        ∂Measure.pi (fun _ : Fin n => μ)) = _
    have h := lintegral_finset_sum (Finset.univ : Finset (Fin n)) (μ := Measure.pi (fun _ : Fin n => μ))
      (f := fun i z => f (z i)) (fun i _ => hf.comp (measurable_pi_apply i))
    rw [h]
    simp_rw [(abt_chart_eval_preserving n μ _).lintegral_comp hf]
    simp [nsmul_eq_mul,mul_assoc]
  simp_rw [hh]
  rw [ENNReal.tsum_mul_right,abt_poisson_first_moment]


theorem abt_poisson_size_bias (r : NNReal) (n : ℕ) :
    poissonMeasure r {n+1} * ((n+1:ℕ):ℝ≥0∞) = poissonMeasure r {n} * (r:ℝ≥0∞) := by
  simp only [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  change ENNReal.ofReal (poissonPMFReal r (n+1)) * ((n+1:ℕ):ℝ≥0∞) =
    ENNReal.ofReal (poissonPMFReal r n) * (r:ℝ≥0∞)
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul poissonPMFReal_nonneg, ← ENNReal.ofReal_mul poissonPMFReal_nonneg]
  congr 1
  unfold poissonPMFReal
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  field_simp
  ring

def abtChartDeleteSum {X : Type*} (f : X × ABTChart X → ℝ≥0∞) : ABTChart X → ℝ≥0∞
  | ⟨0,_⟩ => 0
  | ⟨n+1,z⟩ => ∑ i : Fin (n+1), f (z i, ⟨n, fun j => z (i.succAbove j)⟩)

private theorem abt_chart_delete_mk_measurable {X : Type*} [MeasurableSpace X] (n : ℕ)
    (i : Fin (n+1)) :
    Measurable (fun z : Fin (n+1) → X => (z i, (⟨n, fun j => z (i.succAbove j)⟩ : ABTChart X))) :=
  (measurable_pi_apply i).prodMk ((abt_chart_mk_measurable n).comp
    (measurable_pi_lambda _ fun j => measurable_pi_apply (i.succAbove j)))

theorem abt_chart_delete_measurable {X : Type*} [MeasurableSpace X]
    (f : X × ABTChart X → ℝ≥0∞) (hf : Measurable f) :
    Measurable (abtChartDeleteSum f) := by
  intro S hS
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro n
  cases n with
  | zero =>
    change MeasurableSet ((fun _ : Fin 0 → X => (0:ℝ≥0∞)) ⁻¹' S)
    exact measurable_const hS
  | succ n =>
    change MeasurableSet ((fun z : Fin (n+1) → X =>
      ∑ i : Fin (n+1), f (z i, (⟨n, fun j => z (i.succAbove j)⟩ : ABTChart X))) ⁻¹' S)
    exact (Finset.measurable_sum _ fun i _ => hf.comp (abt_chart_delete_mk_measurable n i)) hS

theorem abt_finite_poisson_chart_mecke {X : Type*} [MeasurableSpace X]
    (r : NNReal) (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X × ABTChart X → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, abtChartDeleteSum f z ∂abtFinitePoissonChart r μ) =
      (r:ℝ≥0∞)*(∫⁻ x, ∫⁻ z, f (x,z) ∂abtFinitePoissonChart r μ ∂μ) := by
  classical
  let seq := fun (n : ℕ) (x : X) =>
    ∫⁻ z : Fin n → X, f (x,⟨n,z⟩) ∂Measure.pi (fun _ : Fin n => μ)
  have fchart (n : ℕ) : Measurable (fun p : X × (Fin n → X) => f (p.1,⟨n,p.2⟩)) :=
    hf.comp (measurable_fst.prodMk ((abt_chart_mk_measurable n).comp measurable_snd))
  have measSeq (n : ℕ) : Measurable (seq n) := (fchart n).lintegral_prod_right'
  have integralChart (x : X) :
      (∫⁻ z, f (x,z) ∂abtFinitePoissonChart r μ) =
      ∑' n : ℕ, poissonMeasure r {n}*seq n x := by
    rw [abtFinitePoissonChart,lintegral_sum_measure]
    congr 1
    funext n
    have hx : Measurable (fun z : ABTChart X => f (x,z)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_smul_measure,lintegral_map hx (abt_chart_mk_measurable n)]
    rfl
  simp_rw [integralChart]
  rw [lintegral_tsum (fun n => (measurable_const.mul (measSeq n)).aemeasurable)]
  simp_rw [lintegral_const_mul _ (measSeq _)]
  rw [← ENNReal.tsum_mul_left]
  rw [abtFinitePoissonChart,lintegral_sum_measure,tsum_eq_zero_add' ENNReal.summable]
  have zero : (∫⁻ z, abtChartDeleteSum f z ∂poissonMeasure r {0} •
      (Measure.pi (fun _ : Fin 0 => μ)).map
        (Sigma.mk (β := fun n : ℕ => Fin n → X) 0)) = 0 := by
    rw [lintegral_smul_measure,lintegral_map (abt_chart_delete_measurable f hf)
      (abt_chart_mk_measurable 0)]
    simp [abtChartDeleteSum]
  rw [zero,zero_add]
  congr 1
  funext n
  rw [lintegral_smul_measure,lintegral_map (abt_chart_delete_measurable f hf)
    (abt_chart_mk_measurable (n+1))]
  change poissonMeasure r {n+1} * (∫⁻ z : Fin (n+1) → X,
    ∑ i : Fin (n+1), f (z i,⟨n,fun j => z (i.succAbove j)⟩)
    ∂Measure.pi (fun _ : Fin (n+1) => μ)) = _
  have split := lintegral_finset_sum (Finset.univ : Finset (Fin (n+1)))
    (μ := Measure.pi (fun _ : Fin (n+1) => μ))
    (f := fun i z => f (z i,⟨n,fun j => z (i.succAbove j)⟩))
    (fun i _ => hf.comp (abt_chart_delete_mk_measurable n i))
  rw [split]
  have term (i : Fin (n+1)) :
      (∫⁻ z : Fin (n+1) → X, f (z i,⟨n,fun j => z (i.succAbove j)⟩)
        ∂Measure.pi (fun _ : Fin (n+1) => μ)) = ∫⁻ x, seq n x ∂μ := by
    have H := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) i).lintegral_comp (fchart n)
    exact H.trans (lintegral_prod _ (fchart n).aemeasurable)
  simp_rw [term]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_assoc]
  rw [abt_poisson_size_bias]
  ac_rfl


theorem abt_chart_iid_product_integral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (g : X → ℝ≥0∞) (hg : Measurable g) (n : ℕ) :
    (∫⁻ z : Fin n → X, ∏ i, g (z i) ∂Measure.pi (fun _ : Fin n => μ)) =
      (∫⁻ x, g x ∂μ)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X) 0
    let F (p : X × (Fin n → X)) := g p.1 * ∏ i, g (p.2 i)
    have hF : Measurable F := (hg.comp measurable_fst).mul
      (Finset.measurable_prod _ fun i _ => hg.comp ((measurable_pi_apply i).comp measurable_snd))
    have ev := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0).lintegral_comp hF
    have H (z : Fin (n+1)→X) : (∏ i, g (z i)) = F (e z) :=
      Fin.prod_univ_succAbove (fun i => g (z i)) 0
    simp_rw [H]
    rw [ev,lintegral_prod _ hF.aemeasurable]
    change (∫⁻ x, ∫⁻ z : Fin n → X, g x * (∏ i, g (z i)) ∂Measure.pi (fun _ : Fin n => μ) ∂μ) = _
    have h (x : X) : (∫⁻ z : Fin n → X, g x * (∏ i, g (z i)) ∂Measure.pi (fun _ : Fin n => μ)) =
        g x * (∫⁻ y, g y ∂μ)^n :=
      (lintegral_const_mul _ (show Measurable (fun z : Fin n → X => ∏ i, g (z i)) from
        Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i))).trans
          (congrArg (fun u => g x*u) ih)
    simp_rw [h]
    rw [lintegral_mul_const _ hg,pow_succ,mul_comm]

theorem abt_poisson_power_series (r : NNReal) (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    (∑' n : ℕ, poissonMeasure r {n} * p^n) =
      ENNReal.ofReal (Real.exp ((r:ℝ)*(p.toReal-1))) := by
  let t := (r:ℝ)*p.toReal
  have pn : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have tn : 0 ≤ t := mul_nonneg r.coe_nonneg pn
  have eq (n : ℕ) :
      poissonMeasure r {n} * p ^ n =
        ENNReal.ofReal (Real.exp (-(r:ℝ))*(t^n/(n.factorial:ℝ))) := by
    rw [poissonMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    change ENNReal.ofReal (Real.exp (-(r:ℝ))*(r:ℝ)^n/(n.factorial:ℝ)) * p ^ n = _
    rw [← ENNReal.ofReal_toReal hp, ← ENNReal.ofReal_pow pn, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [t]
    rw [mul_pow]
    ring
  simp_rw [eq]
  have ex := (NormedSpace.expSeries_div_hasSum_exp ℝ t).mul_left (Real.exp (-(r:ℝ)))
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) ex.summable, ex.tsum_eq,
    ← Real.exp_eq_exp_ℝ, ← Real.exp_add]
  congr 2
  dsimp [t]
  ring

theorem abt_finite_poisson_chart_pgf {X : Type*} [MeasurableSpace X]
    (r : NNReal) (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X → ℝ≥0∞) (hg : Measurable g)
    (gb : ∀ x, g x ≤ 1) :
    (∫⁻ z : ABTChart X, ∏ i, g (z.2 i) ∂abtFinitePoissonChart r μ) =
      ENNReal.ofReal (Real.exp ((r:ℝ)*((∫⁻ x, g x ∂μ).toReal-1))) := by
  let F (z : ABTChart X) := ∏ i, g (z.2 i)
  have hm : Measurable F := by
    intro S hS
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro n
    change MeasurableSet ((fun x : Fin n → X => ∏ i, g (x i)) ⁻¹' S)
    exact (Finset.measurable_prod _ fun i _ => hg.comp (measurable_pi_apply i)) hS
  have p1 : (∫⁻ x, g x ∂μ) ≤ 1 := (lintegral_mono gb).trans_eq (by simp)
  change (∫⁻ z, F z ∂abtFinitePoissonChart r μ) = _
  rw [abtFinitePoissonChart,lintegral_sum_measure,← abt_poisson_power_series _ _
    (ne_top_of_le_ne_top ENNReal.one_ne_top p1)]
  congr 1
  funext n
  rw [lintegral_smul_measure,lintegral_map hm (abt_chart_mk_measurable n)]
  change poissonMeasure r {n} * (∫⁻ z : Fin n → X, ∏ i, g (z i)
    ∂Measure.pi (fun _ : Fin n => μ)) = _
  rw [abt_chart_iid_product_integral μ g hg n]


theorem abt_finite_poisson_chart_laplace {X : Type*} [MeasurableSpace X]
    (r : NNReal) (μ : Measure X) [IsProbabilityMeasure μ]
    (w : X → ℝ) (hw : Measurable w) (wn : ∀ x, 0 ≤ w x) :
    (∫⁻ z : ABTChart X, ENNReal.ofReal (Real.exp (-(∑ i, w (z.2 i)))) ∂abtFinitePoissonChart r μ) =
      ENNReal.ofReal (Real.exp ((r:ℝ)*((∫⁻ x, ENNReal.ofReal (Real.exp (-w x)) ∂μ).toReal-1))) := by
  let g (x : X) := ENNReal.ofReal (Real.exp (-w x))
  have hg : Measurable g := Real.measurable_exp.comp hw.neg |>.ennreal_ofReal
  have gb (x : X) : g x ≤ 1 := by
    change ENNReal.ofReal (Real.exp (-w x)) ≤ _
    rw [← ENNReal.ofReal_one,← Real.exp_zero]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_nonpos.mpr (wn x)))
  have eq (z : ABTChart X) : ENNReal.ofReal (Real.exp (-(∑ i, w (z.2 i)))) = ∏ i, g (z.2 i) := by
    rw [← Finset.sum_neg_distrib,Real.exp_sum]
    exact ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _)
  simp_rw [eq]
  exact abt_finite_poisson_chart_pgf r μ g hg gb

end
end Erdos708
