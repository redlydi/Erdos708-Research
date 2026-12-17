import Erdos708.JointActualFactorial

namespace Erdos708
open Finset Filter Real MeasureTheory Topology ProbabilityTheory
noncomputable section

/-- Two Markov mark channels with the same base data, sampled independently
conditional on that data. The construction uses the pinned compProd API. -/
def jointMarkKernelProd {A B C : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (κ : Kernel A B) (η : Kernel A C) : Kernel A (B × C) :=
  Kernel.compProd κ (η.comap Prod.fst measurable_fst)

theorem joint_mark_kernel_prod_apply {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (κ : Kernel A B) (η : Kernel A C)
    [IsMarkovKernel κ] [IsMarkovKernel η] (a : A) :
    jointMarkKernelProd κ η a = (κ a).prod (η a) := by
  ext s hs
  rw [jointMarkKernelProd,Kernel.compProd_apply hs,Measure.prod_apply hs]
  simp only [Kernel.comap_apply']

instance jointMarkKernelProdMarkov {A B C : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace C] (κ : Kernel A B) (η : Kernel A C)
    [IsMarkovKernel κ] [IsMarkovKernel η] :
    IsMarkovKernel (jointMarkKernelProd κ η) := by
  unfold jointMarkKernelProd
  infer_instance

/-- Conditional finite independent marks. This is a Markov kernel in the
unmarked data; a location-indexed mark kernel can be precomposed with each
measurable location. The exact product-measure identity is below. -/
def jointFiniteMarkKernel {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    [Nonempty B] : (n : ℕ) → (Fin n → Kernel A B) → Kernel A (Fin n → B)
  | 0, _ => Kernel.const A (Measure.dirac (fun j => Fin.elim0 j))
  | n+1, κ =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => B) (0 : Fin (n+1))
      (jointMarkKernelProd (κ 0) (jointFiniteMarkKernel n (fun j => κ ((0 : Fin (n+1)).succAbove j)))).map e.symm

instance jointFiniteMarkKernelMarkov {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [Nonempty B] (n : ℕ) (κ : Fin n → Kernel A B)
    [∀ j, IsMarkovKernel (κ j)] :
    IsMarkovKernel (jointFiniteMarkKernel n κ) := by
  induction n with
  | zero =>
      rw [jointFiniteMarkKernel]
      infer_instance
  | succ n ih =>
      rw [jointFiniteMarkKernel]
      letI := ih (fun j => κ ((0 : Fin (n+1)).succAbove j))
      exact Kernel.IsMarkovKernel.map _ (MeasurableEquiv.measurable _)

theorem joint_finite_mark_kernel_apply {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] [Nonempty B] (n : ℕ) (κ : Fin n → Kernel A B)
    [∀ j, IsMarkovKernel (κ j)] (a : A) :
    jointFiniteMarkKernel n κ a = Measure.pi (fun j => κ j a) := by
  induction n with
  | zero =>
      rw [jointFiniteMarkKernel,Kernel.const_apply,Measure.pi_of_empty]
      congr 1
  | succ n ih =>
      rw [jointFiniteMarkKernel,Kernel.map_apply _ (MeasurableEquiv.measurable _),
        joint_mark_kernel_prod_apply,ih]
      exact ((measurePreserving_piFinSuccAbove (fun j => κ j a) (0 : Fin (n+1))).symm
        (MeasurableEquiv.piFinSuccAbove _ _)).map_eq

/-- Mark the common locations once, mark the extra locations independently,
and use one fresh terminal mark. The optional terminal activates only on
the given measurable base event (outside the length band it is zero). -/
theorem joint_finite_shared_mark_realization
    {A L : Type*} [MeasurableSpace A] [MeasurableSpace L]
    (μ : Measure A) [IsProbabilityMeasure μ]
    (κ : Kernel L (Set.Icc (0:ℝ) 1)) [IsMarkovKernel κ]
    (n m : ℕ) (loc : Fin n → A → L) (extra : Fin m → A → L) (terminal : A → L)
    (lc : ∀ j, Measurable (loc j)) (ec : ∀ j, Measurable (extra j))
    (tc : Measurable terminal) (band : Set A) (bm : MeasurableSet band) (d : ℝ) (dn : 0 ≤ d) :
    let V := Set.Icc (0:ℝ) 1
    let KC := jointFiniteMarkKernel n (fun j => κ.comap (loc j) (lc j))
    let KE := jointFiniteMarkKernel m (fun j => κ.comap (extra j) (ec j))
    let KJ := κ.comap terminal tc
    let markLaw := μ.compProd (jointMarkKernelProd (jointMarkKernelProd KC KE) KJ)
    let C := fun a : A × ((Fin n → V) × (Fin m → V)) × V => ∑ j, (a.2.1.1 j:ℝ)
    let E := fun a : A × ((Fin n → V) × (Fin m → V)) × V => ∑ j, (a.2.1.2 j:ℝ)
    let J := fun a : A × ((Fin n → V) × (Fin m → V)) × V => by
      classical exact if a.1 ∈ band then (a.2.2:ℝ) else 0
    ∃ (ρ : Measure (ℝ × ℝ × ℝ)), IsProbabilityMeasure ρ ∧
      (∀ᵐ a ∂ρ, 0 ≤ a.2.1 ∧ a.2.2 ≤ 1 ∧
        a.1+a.2.2 ≤ ((n+m+1:ℕ):ℝ) ∧ a.1+a.2.1 ≤ ((n+m+1:ℕ):ℝ)) ∧
      Integrable (fun a => max (a.1+a.2.2-d-1) 0) ρ ∧
      Integrable (fun a => max (a.1+a.2.1-d) 0) ρ ∧
      (∫ a, max (a.1+a.2.2-d-1) 0 ∂ρ) = (∫ a, max (C a+J a-d-1) 0 ∂markLaw) ∧
      (∫ a, max (a.1+a.2.1-d) 0 ∂ρ) = (∫ a, max (C a+E a-d) 0 ∂markLaw) := by
  classical
  intro V KC KE KJ markLaw C E J
  let G (a : A × ((Fin n → V) × (Fin m → V)) × V) := (C a,E a,J a)
  have cm : Measurable C := Finset.measurable_sum _ fun j _ =>
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp
      (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  have em : Measurable E := Finset.measurable_sum _ fun j _ =>
    measurable_subtype_coe.comp ((measurable_pi_apply j).comp
      (measurable_snd.comp (measurable_fst.comp measurable_snd)))
  have jm : Measurable J := by
    change Measurable (fun a : A × ((Fin n → V) × (Fin m → V)) × V =>
      if a.1 ∈ band then (a.2.2:ℝ) else 0)
    exact Measurable.ite (bm.preimage measurable_fst)
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)) measurable_const
  have gm : Measurable G := cm.prodMk (em.prodMk jm)
  let ρ := markLaw.map G
  letI : IsProbabilityMeasure markLaw := by dsimp [markLaw,KC,KE,KJ]; infer_instance
  letI : IsProbabilityMeasure ρ := ⟨by rw [show ρ=markLaw.map G from rfl, Measure.map_apply gm MeasurableSet.univ, Set.preimage_univ]; exact measure_univ⟩
  have en (a : A × ((Fin n → V) × (Fin m → V)) × V) : 0 ≤ E a :=
    sum_nonneg (fun j _ => (a.2.1.2 j).2.1)
  have eu (a : A × ((Fin n → V) × (Fin m → V)) × V) : E a ≤ m := by
    exact (sum_le_sum (g := fun _ => (1:ℝ)) (fun j _ => (a.2.1.2 j).2.2)).trans_eq (by simp)
  have cu (a : A × ((Fin n → V) × (Fin m → V)) × V) : C a ≤ n := by
    exact (sum_le_sum (g := fun _ => (1:ℝ)) (fun j _ => (a.2.1.1 j).2.2)).trans_eq (by simp)
  have ju (a : A × ((Fin n → V) × (Fin m → V)) × V) : J a ≤ 1 := by
    dsimp [J]
    split_ifs
    · exact a.2.2.2.2
    · norm_num
  have gi : ∀ᵐ a ∂ρ, 0 ≤ a.2.1 ∧ a.2.2 ≤ 1 ∧
      a.1+a.2.2 ≤ ((n+m+1:ℕ):ℝ) ∧ a.1+a.2.1 ≤ ((n+m+1:ℕ):ℝ) := by
    rw [ae_map_iff gm.aemeasurable]
    · refine Filter.Eventually.of_forall (fun a => ⟨en a,ju a,?_,?_⟩)
      · change C a+J a ≤ ((n+m+1:ℕ):ℝ)
        push_cast
        linarith only [cu a,ju a,Nat.cast_nonneg (α:=ℝ) m]
      · change C a+E a ≤ ((n+m+1:ℕ):ℝ)
        push_cast
        linarith only [cu a,eu a]
    · exact (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
        ((measurableSet_le (measurable_snd.comp measurable_snd) measurable_const).inter
          ((measurableSet_le (measurable_fst.add (measurable_snd.comp measurable_snd)) measurable_const).inter
            (measurableSet_le (measurable_fst.add (measurable_fst.comp measurable_snd)) measurable_const)))
  let f (a : ℝ × ℝ × ℝ) := max (a.1+a.2.2-d-1) 0
  let g (a : ℝ × ℝ × ℝ) := max (a.1+a.2.1-d) 0
  have fm : Measurable f := (((measurable_fst.add (measurable_snd.comp measurable_snd)).sub_const _).sub_const _).max measurable_const
  have g'm : Measurable g := ((measurable_fst.add (measurable_fst.comp measurable_snd)).sub_const _).max measurable_const
  have fi : Integrable f ρ := by
    apply (integrable_map_measure fm.aestronglyMeasurable gm.aemeasurable).mpr
    apply Integrable.mono' (integrable_const (n:ℝ)) (fm.comp gm).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun a => by
      change ‖max (C a+J a-d-1) 0‖ ≤ (n:ℝ)
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith only [cu a,ju a,dn]) (by positivity))
  have g'i : Integrable g ρ := by
    apply (integrable_map_measure g'm.aestronglyMeasurable gm.aemeasurable).mpr
    apply Integrable.mono' (integrable_const ((n:ℝ)+m)) (g'm.comp gm).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun a => by
      change ‖max (C a+E a-d) 0‖ ≤ (n:ℝ)+m
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith only [cu a,eu a,dn]) (by positivity))
  exact ⟨ρ,inferInstance,gi,fi,g'i,integral_map gm.aemeasurable fm.aestronglyMeasurable,
    integral_map gm.aemeasurable g'm.aestronglyMeasurable⟩

/-- Any injective choice of slots of a finite array of independent marks
has exactly the corresponding independent product law. In particular,
both overlapping selections of common slots keep the same marks. -/
theorem joint_finite_mark_injective_marginal
    {I J B : Type*} [Fintype I] [Fintype J] [MeasurableSpace B]
    (μ : I → Measure B) [∀ i, IsProbabilityMeasure (μ i)]
    (j : J → I) (inj : Function.Injective j) :
    (Measure.pi μ).map (fun a : I → B => fun i : J => a (j i)) =
      Measure.pi (fun i : J => μ (j i)) := by
  classical
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  have mm : Measurable (fun a : I → B => fun i : J => a (j i)) :=
    measurable_pi_iff.mpr (fun i => measurable_pi_apply (j i))
  let t (i : I) := if h : ∃ k, j k=i then s h.choose else Set.univ
  have selected (k : J) : t (j k)=s k := by
    have h : ∃ l, j l=j k := ⟨k,rfl⟩
    change (if h : ∃ l, j l=j k then s h.choose else Set.univ) = s k
    rw [dif_pos h]
    exact congrArg s (inj h.choose_spec)
  have tm (i : I) : MeasurableSet (t i) := by
    dsimp [t]
    split_ifs with h
    · exact hs h.choose
    · exact MeasurableSet.univ
  have pre :
      (fun a : I → B => fun i : J => a (j i)) ⁻¹' Set.pi Set.univ s = Set.pi Set.univ t := by
    ext a
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies]
    constructor
    · intro h i
      by_cases exists' : ∃ k, j k=i
      · obtain ⟨k,rfl⟩ := exists'
        rw [selected]
        exact h k
      · simp [t,exists']
    · intro h i
      simpa only [selected] using h (j i)
  rw [Measure.map_apply mm (MeasurableSet.pi Set.countable_univ (fun i _ => hs i)),
    pre,Measure.pi_pi]
  calc
    _ = ∏ i ∈ (univ : Finset J).image j, μ i (t i) := by
      symm
      apply prod_subset (subset_univ _)
      intro i _ hi
      have hh : ¬∃ k, j k=i := fun ⟨k,eq⟩ => hi (mem_image.mpr ⟨k,mem_univ _,eq⟩)
      simp [t,hh,measure_univ]
    _ = ∏ k : J, μ (j k) (t (j k)) := prod_image inj.injOn
    _ = _ := prod_congr rfl fun k _ => by rw [selected]

/-- Count-strata can be recombined without bounding the number of Poisson
gaps. Finite weighted first moment of the strata suffices for both hinges.
The probability measure supplied to the scalar comparison is the genuine
countable mixture of the strata. -/
theorem joint_countable_shared_mark_sum {ι : Type*} [Countable ι]
    (μ : ι → Measure (ℝ × ℝ × ℝ)) (L : ι → ℕ) (d : ℝ) (dn : 0 ≤ d)
    (total : (∑' i, μ i Set.univ) = 1)
    (moment : (∑' i, (L i : ENNReal)*μ i Set.univ) < ⊤)
    (support : ∀ i, ∀ᵐ a ∂μ i, 0 ≤ a.2.1 ∧ a.2.2 ≤ 1 ∧
      a.1+a.2.2 ≤ (L i:ℝ) ∧ a.1+a.2.1 ≤ (L i:ℝ)) :
    let ρ := Measure.sum μ
    let f := fun a : ℝ × ℝ × ℝ => max (a.1+a.2.2-d-1) 0
    let g := fun a : ℝ × ℝ × ℝ => max (a.1+a.2.1-d) 0
    IsProbabilityMeasure ρ ∧ (∀ᵐ a ∂ρ, 0 ≤ a.2.1 ∧ a.2.2 ≤ 1) ∧
      Integrable f ρ ∧ Integrable g ρ ∧
      (∫ a, f a ∂ρ) = ∑' i, ∫ a, f a ∂μ i ∧
      (∫ a, g a ∂ρ) = ∑' i, ∫ a, g a ∂μ i := by
  intro ρ f g
  have probs : IsProbabilityMeasure ρ :=
    ⟨by rw [show ρ=Measure.sum μ from rfl, Measure.sum_apply _ MeasurableSet.univ,total]⟩
  have bound : ∀ᵐ a ∂ρ, 0 ≤ a.2.1 ∧ a.2.2 ≤ 1 := by
    apply Measure.ae_sum_iff.mpr
    intro i
    filter_upwards [support i] with a ha using ⟨ha.1,ha.2.1⟩
  have fm : Measurable f := (((measurable_fst.add (measurable_snd.comp measurable_snd)).sub_const _).sub_const _).max measurable_const
  have gm : Measurable g := ((measurable_fst.add (measurable_fst.comp measurable_snd)).sub_const _).max measurable_const
  have integr (F : ℝ × ℝ × ℝ → ℝ) (meas : Measurable F)
      (bb : ∀ i, ∀ᵐ a ∂μ i, ‖F a‖ ≤ (L i:ℝ)) : Integrable F ρ := by
    refine ⟨meas.aestronglyMeasurable,?_⟩
    change (∫⁻ a, ‖F a‖ₑ ∂Measure.sum μ) < ⊤
    rw [lintegral_sum_measure]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun i => ?_)) moment
    calc
      _ ≤ ∫⁻ _a, (L i : ENNReal) ∂μ i := lintegral_mono_ae (by
        filter_upwards [bb i] with a ha
        rw [← ofReal_norm]
        exact (ENNReal.ofReal_le_ofReal ha).trans_eq (by simp))
      _ = _ := lintegral_const _
  have fI : Integrable f ρ := integr f fm (fun i => by
    filter_upwards [support i] with a ha
    change ‖max (a.1+a.2.2-d-1) 0‖ ≤ (L i:ℝ)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [ha.2.2.1,dn]) (by positivity))
  have gI : Integrable g ρ := integr g gm (fun i => by
    filter_upwards [support i] with a ha
    change ‖max (a.1+a.2.1-d) 0‖ ≤ (L i:ℝ)
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith only [ha.2.2.2,dn]) (by positivity))
  exact ⟨probs,bound,fI,gI,integral_sum_measure fI,integral_sum_measure gI⟩

/-- Fubini for separated nonnegative measurable tests on a finite product. -/
theorem joint_finite_lintegral_product {L : Type*} [MeasurableSpace L]
    (n : ℕ) (μ : Fin n → Measure L) [∀ i, IsFiniteMeasure (μ i)]
    (f : Fin n → L → ENNReal) (fm : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero =>
      simp only [Finset.univ_eq_empty,prod_empty,lintegral_one]
      exact Measure.pi_empty_univ _
  | succ n ih =>
      let i : Fin (n+1) := 0
      let F (a : L × (Fin n → L)) := f i a.1 * ∏ j, f (i.succAbove j) (a.2 j)
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => L) i
      have mp := measurePreserving_piFinSuccAbove μ i
      have fm' : Measurable F := (fm i).comp measurable_fst |>.mul
        (Finset.measurable_prod _ fun j _ =>
          (fm _).comp ((measurable_pi_apply j).comp measurable_snd))
      have expr (x : Fin (n+1) → L) : F (e x) = ∏ j, f j (x j) := by
        dsimp [F, e]
        rw [i.prod_univ_succAbove]
        rfl
      calc
        _ = ∫⁻ x, F (e x) ∂Measure.pi μ := lintegral_congr_ae (ae_of_all _ fun x => (expr x).symm)
        _ = ∫⁻ z, F z ∂((μ i).prod <| Measure.pi fun j => μ (i.succAbove j)) :=
          mp.lintegral_comp fm'
        _ = _ := by
          rw [lintegral_prod _ fm'.aemeasurable, i.prod_univ_succAbove]
          dsimp [F]
          have tail : Measurable (fun y : Fin n → L => ∏ j, f (i.succAbove j) (y j)) :=
            Finset.measurable_prod _ fun j _ => (fm (i.succAbove j)).comp (measurable_pi_apply j)
          simp_rw [lintegral_const_mul _ tail,ih (fun j => μ (i.succAbove j))
            (fun j => f (i.succAbove j)) (fun j => fm _)]
          rw [lintegral_mul_const _ (fm i)]

/-- Marking independent location coordinates gives independent marked
coordinates. This identity allows restriction by any measurable event
on the location tuple, in particular the source simplex event. -/
theorem joint_finite_mark_product_compProd {L B : Type*}
    [MeasurableSpace L] [MeasurableSpace B] [Nonempty B]
    (n : ℕ) (μ : Measure L) [IsFiniteMeasure μ]
    (κ : Kernel L B) [IsMarkovKernel κ] :
    let K := jointFiniteMarkKernel n (fun i => κ.comap (fun x : Fin n → L => x i) (measurable_pi_apply i))
    let join := fun a : (Fin n → L) × (Fin n → B) => fun i => (a.1 i,a.2 i)
    ((Measure.pi (fun _ : Fin n => μ)).compProd K).map join =
      Measure.pi (fun _ : Fin n => μ.compProd κ) := by
  classical
  intro K join
  have jm : Measurable join := measurable_pi_iff.mpr (fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  apply (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply jm (MeasurableSet.pi Set.countable_univ (fun i _ => hs i)),
    Measure.compProd_apply ((MeasurableSet.pi Set.countable_univ (fun i _ => hs i)).preimage jm)]
  have split (a : Fin n → L) :
      Prod.mk a ⁻¹' (join ⁻¹' Set.pi Set.univ s) =
        Set.pi Set.univ (fun i => Prod.mk (a i) ⁻¹' s i) := by
    ext x; simp [join]
  have aa (a : Fin n → L) :
      K a (Prod.mk a ⁻¹' (join ⁻¹' Set.pi Set.univ s)) =
      ∏ i, κ (a i) (Prod.mk (a i) ⁻¹' s i) := by
    rw [split]
    change jointFiniteMarkKernel n
      (fun i => κ.comap (fun x : Fin n → L => x i) (measurable_pi_apply i)) a _ = _
    rw [joint_finite_mark_kernel_apply,Measure.pi_pi]
    rfl
  simp_rw [aa,Measure.compProd_apply (hs _)]
  exact joint_finite_lintegral_product n (fun _ => μ)
    (fun i a => κ a (Prod.mk a ⁻¹' s i))
    (fun i => Kernel.measurable_kernel_prodMk_left (hs i))

/-- Coordinatewise marking commutes with the measurable location-only
restriction defining the canonical simplex. -/
theorem joint_finite_mark_product_compProd_restrict {L B : Type*}
    [MeasurableSpace L] [MeasurableSpace B] [Nonempty B]
    (n : ℕ) (μ : Measure L) [IsFiniteMeasure μ]
    (κ : Kernel L B) [IsMarkovKernel κ] (S : Set (Fin n → L)) (sm : MeasurableSet S) :
    let K := jointFiniteMarkKernel n (fun i => κ.comap (fun x : Fin n → L => x i) (measurable_pi_apply i))
    let join := fun a : (Fin n → L) × (Fin n → B) => fun i => (a.1 i,a.2 i)
    let T := (fun z : Fin n → (L × B) => fun i => (z i).1) ⁻¹' S
    (((Measure.pi (fun _ : Fin n => μ)).restrict S).compProd K).map join =
      (Measure.pi (fun _ : Fin n => μ.compProd κ)).restrict T := by
  intro K join T
  let base := Measure.pi (fun _ : Fin n => μ)
  have jm : Measurable join := measurable_pi_iff.mpr (fun i =>
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have tm : MeasurableSet T := sm.preimage (measurable_pi_iff.mpr (fun i =>
    measurable_fst.comp (measurable_pi_apply i)))
  have pres : join ⁻¹' T = Prod.fst ⁻¹' S := rfl
  have pm : MeasurableSet (Prod.fst ⁻¹' S : Set ((Fin n → L) × (Fin n → B))) :=
    sm.preimage measurable_fst
  have baseEq : (base.compProd K).map join = Measure.pi (fun _ : Fin n => μ.compProd κ) :=
    joint_finite_mark_product_compProd n μ κ
  rw [← baseEq,Measure.restrict_map jm tm,pres]
  congr 1
  ext V vm
  rw [Measure.restrict_apply vm,Measure.compProd_apply (vm.inter pm),Measure.compProd_apply vm]
  rw [← lintegral_indicator sm]
  apply lintegral_congr
  intro a
  by_cases ha : a ∈ S
  · rw [Set.indicator_of_mem ha]
    congr 1
    ext x; simp [ha]
  · rw [Set.indicator_of_not_mem ha]
    have eq : Prod.mk a ⁻¹' (V ∩ Prod.fst ⁻¹' S) = ∅ := by
      ext x; simp [ha]
    rw [eq,measure_empty]

end
end Erdos708
