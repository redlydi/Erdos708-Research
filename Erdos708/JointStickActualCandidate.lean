import Erdos708.JointStickInfiniteLimit
import Erdos708.JointFiniteSharedMarking
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Probability.Kernel.MeasurableIntegral

namespace Erdos708
open Finset MeasureTheory Filter
open scoped Topology ENNReal
noncomputable section
/-- Exact conversion of a uniform ratio integral to an absolute
first-piece length integral. -/
theorem joint_stick_uniform_absolute (t : ℝ) (tp : 0<t) (f : ℝ → ℝ) :
    (∫ v, f (t*v) ∂jointStickUniform) = (∫ u in Set.Ioo 0 t, f u)/t := by
  let G := (Set.Ioo 0 t).indicator f
  have eq (v : ℝ) : (Set.Ioo (0:ℝ) 1).indicator (fun z => f (t*z)) v = G (t*v) := by
    have h : v∈Set.Ioo (0:ℝ) 1 ↔ t*v∈Set.Ioo 0 t := by
      simp only [Set.mem_Ioo]
      rw [mul_pos_iff_of_pos_left tp]
      have hh : t*v<t ↔ v<1 := by
        simpa only [mul_one] using (mul_lt_mul_left tp : t*v<t*1 ↔ v<1)
      rw [hh]
    by_cases v1 : v∈Set.Ioo (0:ℝ) 1
    · rw [Set.indicator_of_mem v1,show G (t*v)=f (t*v) from Set.indicator_of_mem (h.mp v1) _]
    · rw [Set.indicator_of_not_mem v1,show G (t*v)=0 from Set.indicator_of_not_mem (fun z => v1 (h.mpr z)) _]
  change (∫ v in Set.Ioo (0:ℝ) 1, f (t*v)) = _
  rw [← integral_indicator measurableSet_Ioo]
  simp_rw [eq]
  rw [Measure.integral_comp_mul_left,abs_of_pos (inv_pos.mpr tp),smul_eq_mul,mul_comm,← div_eq_mul_inv]
  rw [integral_indicator measurableSet_Ioo]

/-- The actual infinite test recursion in the same absolute-unit
normalization as the candidate Lebesgue-density recursion. -/
theorem joint_stick_infinite_expectation_recursion_absolute
    (j : ℕ) (t c K : ℝ) (f : (Fin (j+1) → ℝ) → ℝ)
    (tp : 0<t) (cp : 0<c) (Kn : 0≤K) (fm : Measurable f)
    (support : ∀ x : Fin (j+1) → ℝ, (∃ i, x i<c) → f x=0)
    (bound : ∀ x, |f x|≤K) :
    jointStickExpectation (j+1) t f =
      ((∫ u in Set.Ioo 0 t, jointStickExpectation (j+1) (t-u) f)+
      ∑ i : Fin (j+1), ∫ u in Set.Ioo 0 t,
        jointStickExpectation j (t-u)
          (fun z => f (Fin.insertNth (α := fun _ => ℝ) i u z)))/t := by
  rw [joint_stick_infinite_expectation_recursion j t c K f tp.le cp Kn fm support bound]
  have first : (fun v => jointStickExpectation (j+1) (t*(1-v)) f) =
      fun v => jointStickExpectation (j+1) (t-t*v) f := by
    funext v
    rw [mul_sub,mul_one]
  rw [first,joint_stick_uniform_absolute t tp (fun u => jointStickExpectation (j+1) (t-u) f)]
  have split (i : Fin (j+1)) :
      (∫ v,jointStickExpectation j (t*(1-v))
        (fun z => f (Fin.insertNth (α := fun _ => ℝ) i (t*v) z)) ∂jointStickUniform) =
      (∫ u in Set.Ioo 0 t,jointStickExpectation j (t-u)
        (fun z => f (Fin.insertNth (α := fun _ => ℝ) i u z)))/t := by
    convert joint_stick_uniform_absolute t tp (fun u => jointStickExpectation j (t-u)
      (fun z => f (Fin.insertNth (α := fun _ => ℝ) i u z))) using 1
    apply integral_congr_ae
    filter_upwards [] with v
    rw [mul_sub,mul_one]
  simp_rw [split]
  rw [← sum_div,← add_div]



/-- Candidate test functional for the original unmarked density (4). A
measurable marked test is first averaged against its coordinatewise
conditional mark kernel, leaving this same location test. -/
def jointStickCandidate (j : ℕ) (t : ℝ) (f : (Fin j → ℝ) → ℝ) : ℝ :=
  ∫ x, f x*jointStickDensity univ t x

/-- Uniform compact-band conditions sufficient to compare each actual
test expectation with its candidate. The remaining analytic obligations
here are integrability and a bound for Borel tests on the fixed band,
not assumptions about the stick law. -/
def JointStickBandAnalytic (c : ℝ) : Prop :=
  (∀ (j : ℕ) (K : ℝ) (f : (Fin j → ℝ) → ℝ),
    0≤K → Measurable f → (∀ x, (∃ i, x i<c) → f x=0) → (∀ x, |f x|≤K) →
    ∃ B : ℝ, 0≤B ∧ (∀ t∈Set.Ioo (0:ℝ) 1, |jointStickCandidate j t f|≤B) ∧
      ∀ t∈Set.Ioc (0:ℝ) 1,
        IntegrableOn (fun u => jointStickCandidate j (t-u) f) (Set.Ioo 0 t)) ∧
  (∀ (j : ℕ) (K : ℝ) (f : (Fin (j+1) → ℝ) → ℝ),
    0≤K → Measurable f → (∀ x, (∃ i, x i<c) → f x=0) → (∀ x, |f x|≤K) →
    ∀ t∈Set.Ioc (0:ℝ) 1, Integrable (fun y : ℝ × (Fin (j+1) → ℝ) =>
      f y.2*jointStickDensity univ (t-y.1) y.2)
      ((volume.restrict (Set.Ioo 0 t)).prod volume) ∧
      ∀ i : Fin (j+1), Integrable (fun x => f x*x i*jointStickDensity univ t x))

theorem joint_stick_actual_integral_abs_bound
    (j : ℕ) (t c K : ℝ) (f : (Fin j → ℝ) → ℝ)
    (tn : 0≤t) (cp : 0<c) (Kn : 0≤K) (fm : Measurable f)
    (support : ∀ x, (∃ i, x i<c) → f x=0) (bound : ∀ x, |f x|≤K) :
    |jointStickExpectation j t f|≤K*(t/c)^j := by
  have converge := joint_stick_infinite_expectation_limit j t c K f tn cp Kn fm support bound
  have lim : Tendsto (fun n => |∫ u,jointStickPrefixTest j n t u f ∂jointStickInfiniteLaw|)
      atTop (𝓝 |jointStickExpectation j t f|) := continuous_abs.continuousAt.tendsto.comp converge
  apply le_of_tendsto lim
  apply Eventually.of_forall
  intro n
  let G (u : ℕ → ℝ) := jointStickPrefixTest j n t u f
  have b : ∀ᵐ u ∂jointStickInfiniteLaw, ‖G u‖≤K*(t/c)^j := by
    filter_upwards [joint_stick_infinite_ae_uniform] with u hu
    simpa only [Real.norm_eq_abs] using joint_stick_prefix_test_bound j n t c K u f tn cp hu Kn support bound
  have int : Integrable G jointStickInfiniteLaw := (integrable_const (K*(t/c)^j)).mono
    (joint_stick_prefix_test_measurable j n t f fm).aestronglyMeasurable
    (b.mono (fun _ hu => hu.trans (le_abs_self _)))
  exact abs_integral_le_integral_abs.trans ((integral_mono_ae int.abs (integrable_const _)
    (by simpa only [Real.norm_eq_abs] using b)).trans_eq (by simp))

theorem joint_stick_actual_recursion_integrable
    (j : ℕ) (t c K : ℝ) (f : (Fin j → ℝ) → ℝ)
    (tp : 0<t) (cp : 0<c) (Kn : 0≤K) (fm : Measurable f)
    (support : ∀ x, (∃ i, x i<c) → f x=0) (bound : ∀ x, |f x|≤K) :
    IntegrableOn (fun u => jointStickExpectation j (t-u) f) (Set.Ioo 0 t) := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioo 0 t)
  let μ := ν.prod jointStickInfiniteLaw
  have v : ∀ᵐ x ∂ν, x∈Set.Ioo 0 t := ae_restrict_mem measurableSet_Ioo
  have v' : ∀ᵐ p ∂μ, p.1∈Set.Ioo 0 t :=
    (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := jointStickInfiniteLaw)).ae v
  have ur : ∀ᵐ p ∂μ, ∀ i, 0≤p.2 i ∧ p.2 i≤1 :=
    (Measure.quasiMeasurePreserving_snd (μ := ν) (ν := jointStickInfiniteLaw)).ae
      joint_stick_infinite_ae_uniform
  have tr : ∀ᵐ p ∂μ, 0≤t-p.1 ∧ t-p.1≤t := by
    filter_upwards [v'] with p hp
    exact ⟨sub_nonneg.mpr hp.2.le,sub_le_self _ hp.1.le⟩
  letI : IsFiniteMeasure ν := ⟨by simp [ν,Real.volume_Ioo]⟩
  have int := joint_stick_infinite_test_integrable_param μ j t c K
    (fun p => t-p.1) Prod.snd (fun p => f p.2) cp Kn
    (measurable_const.sub measurable_fst) measurable_snd (fm.comp measurable_snd)
    tr ur (fun _ => support) (fun _ => bound)
  exact int.integral_prod_left

/-- (4), weak form: any bounded Borel test on the fixed band has the
same actual infinite-stick expectation and candidate factorial integral,
assuming only the explicit compact-band integration budgets. -/
theorem joint_stick_actual_candidate_of_band (c : ℝ) (cp : 0<c) (cu : c≤1)
    (analytic : JointStickBandAnalytic c) :
    ∀ (j : ℕ) (K : ℝ) (f : (Fin j → ℝ) → ℝ), 0≤K → Measurable f →
      (∀ x, (∃ i, x i<c) → f x=0) → (∀ x, |f x|≤K) →
      ∀ t∈Set.Ioc (0:ℝ) 1, jointStickExpectation j t f=jointStickCandidate j t f := by
  classical
  intro j
  induction j with
  | zero =>
    intro K f _ _ _ _ t ht
    let x : Fin 0 → ℝ := Fin.elim0
    have ep (u : ℕ → ℝ) (n : ℕ) : jointStickPrefixTest 0 n t u f=f x := by
      let q : Fin 0 ↪ Fin n := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
      haveI : Unique (Fin 0 ↪ Fin n) := ⟨⟨q⟩,fun a =>
        Function.Embedding.ext (fun i => Fin.elim0 i)⟩
      rw [jointStickPrefixTest,Fintype.sum_unique]
      exact congrArg f (Subsingleton.elim _ _)
    have inf (u : ℕ → ℝ) : jointStickInfiniteTest 0 t u f=f x := by
      unfold jointStickInfiniteTest
      simp only [ep]
      exact tendsto_const_nhds.limUnder_eq
    rw [jointStickExpectation]
    simp_rw [inf]
    rw [integral_const]
    have dens (q : Fin 0 → ℝ) : jointStickDensity univ t q=1 := by
      simp [jointStickDensity,ht.1]
    unfold jointStickCandidate
    simp_rw [dens,mul_one,fun q => congrArg f (Subsingleton.elim q x)]
    haveI : IsProbabilityMeasure (volume : Measure (Fin 0 → ℝ)) := by
      constructor
      rw [volume_pi,Measure.pi_empty_univ]
    simp
  | succ j ih =>
    intro K f Kn fm support bound t ht
    let diff (v : ℝ) := if 0<v then
      jointStickExpectation (j+1) v f-jointStickCandidate (j+1) v f else 0
    obtain ⟨B,Bn,hB,ci⟩ := analytic.1 (j+1) K f Kn fm support bound
    have cut (v : ℝ) (hv : v<c) : diff v=0 := by
      by_cases vn : 0<v
      · have fst (u : ℕ → ℝ) (hu : ∀ i, 0≤u i ∧ u i≤1) :
            jointStickInfiniteTest (j+1) v u f=0 := by
          have each (n : ℕ) : jointStickPrefixTest (j+1) n v u f=0 := by
            unfold jointStickPrefixTest
            apply sum_eq_zero
            intro q _
            apply support
            refine ⟨0,lt_of_not_ge (fun bad => ?_)⟩
            let n' := (q 0).val+1
            have big : 1≤((range n').filter (fun i => c≤jointStickPart v u i)).card :=
              card_pos.mpr ⟨(q 0).val,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_self _),bad⟩⟩
            have rank := joint_stick_truncated_rank v c u n' vn.le hu
            have r := (mul_le_mul_of_nonneg_left (by exact_mod_cast big : (1:ℝ)≤((range n').filter (fun i => c≤jointStickPart v u i)).card) cp.le).trans rank
            linarith
          unfold jointStickInfiniteTest
          simp only [each]
          exact tendsto_const_nhds.limUnder_eq
        have h1 : jointStickExpectation (j+1) v f=0 := by
          apply integral_eq_zero_of_ae
          exact (joint_stick_infinite_ae_uniform.mono (fun u hu => fst u hu))
        have h2 : jointStickCandidate (j+1) v f=0 := by
          unfold jointStickCandidate
          apply integral_eq_zero_of_ae
          apply ae_of_all
          intro x
          by_cases h : ∃ i, x i<c
          · simp [support x h]
          · have pos (i : Fin (j+1)) : 0≤x i := cp.le.trans (le_of_not_gt (fun b => h ⟨i,b⟩))
            have rank : c≤∑ i,x i := (le_of_not_gt (fun b => h ⟨0,b⟩)).trans
              (single_le_sum (fun i _ => pos i) (mem_univ 0))
            simp [jointStickDensity,not_lt_of_ge (hv.le.trans rank)]
        simp [diff,h1,h2]
      · simp [diff,vn]
    have db (v : ℝ) (hv : v∈Set.Ioo (0:ℝ) 1) : |diff v|≤K*(1/c)^(j+1)+B := by
      rw [show diff v=jointStickExpectation (j+1) v f-jointStickCandidate (j+1) v f from if_pos hv.1]
      have h := joint_stick_actual_integral_abs_bound (j+1) v c K f hv.1.le cp Kn fm support bound
      have le := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg hv.1.le cp.le) (div_le_div_of_nonneg_right hv.2.le cp.le) (j+1)) Kn
      have hab : |jointStickExpectation (j+1) v f-jointStickCandidate (j+1) v f| ≤
          |jointStickExpectation (j+1) v f|+|jointStickCandidate (j+1) v f| := by
        simpa only [sub_eq_add_neg,abs_neg] using
          abs_add_le (jointStickExpectation (j+1) v f) (-jointStickCandidate (j+1) v f)
      exact hab.trans (add_le_add (h.trans le) (hB v hv))
    have di (v : ℝ) (hv : v∈Set.Ioc (0:ℝ) 1) :
        IntegrableOn (fun u => diff (v-u)) (Set.Ioo 0 v) := by
      have h := (joint_stick_actual_recursion_integrable (j+1) v c K f hv.1 cp Kn fm support bound).sub (ci v hv)
      apply h.congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with u hu
      exact (if_pos (sub_pos.mpr hu.2)).symm
    have dr (v : ℝ) (hv : v∈Set.Ioc (0:ℝ) 1) :
        diff v=(∫ u in Set.Ioo 0 v, diff (v-u))/v := by
      obtain ⟨sk,tk⟩ := analytic.2 j K f Kn fm support bound v hv
      have C := joint_stick_density_weak_recursion j v c hv.1 cp f support sk tk
      change ((∫ u in Set.Ioo 0 v, jointStickCandidate (j+1) (v-u) f)+
        ∑ i : Fin (j+1), ∫ u in Set.Ioo 0 v, jointStickCandidate j (v-u)
          (fun z => f (Fin.insertNth (α := fun _ => ℝ) i u z)))/v =
        jointStickCandidate (j+1) v f at C
      have same (i : Fin (j+1)) :
        (∫ u in Set.Ioo 0 v, jointStickExpectation j (v-u)
          (fun z => f (Fin.insertNth (α := fun _ => ℝ) i u z))) =
        ∫ u in Set.Ioo 0 v, jointStickCandidate j (v-u)
          (fun z => f (Fin.insertNth (α := fun _ => ℝ) i u z)) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro u hu
        let g (z : Fin j → ℝ) := f (Fin.insertNth (α := fun _ => ℝ) i u z)
        have gm : Measurable g := by
          apply fm.comp
          apply measurable_pi_iff.mpr
          intro k
          by_cases h : k=i
          · subst k
            simp only [Fin.insertNth_apply_same]
            exact measurable_const
          · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
            simpa only [Fin.insertNth_apply_succAbove] using (measurable_pi_apply l (X := fun _ : Fin j => ℝ))
        have gs (z : Fin j → ℝ) (hz : ∃ k, z k<c) : g z=0 := by
          obtain ⟨k,hk⟩ := hz
          apply support
          exact ⟨i.succAbove k,by simpa only [Fin.insertNth_apply_succAbove] using hk⟩
        exact ih K g Kn gm gs (fun _ => bound _) _ ⟨sub_pos.mpr hu.2,by linarith [hv.2,hu.1]⟩
      have A := joint_stick_infinite_expectation_recursion_absolute j v c K f hv.1 cp Kn fm support bound
      simp_rw [same] at A
      have eq : (∫ u in Set.Ioo 0 v, diff (v-u)) =
          ∫ u in Set.Ioo 0 v, (jointStickExpectation (j+1) (v-u) f-jointStickCandidate (j+1) (v-u) f) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro u hu
        exact if_pos (sub_pos.mpr hu.2)
      rw [eq,integral_sub
        (joint_stick_actual_recursion_integrable (j+1) v c K f hv.1 cp Kn fm support bound)
        (ci v hv),show diff v=jointStickExpectation (j+1) v f-jointStickCandidate (j+1) v f from if_pos hv.1,
        A,← C]
      ring
    have h := joint_stick_residual_recursion_unique diff c _ cp cu
      (by positivity) cut db di dr t ht
    exact sub_eq_zero.mp (by simpa only [diff,if_pos ht.1] using h)



/-- Unit cube containing the entire positive simplex at residual length
at most one. -/
def jointStickCube (j : ℕ) : Set (Fin j → ℝ) :=
  Set.univ.pi (fun _ => Set.Icc (0:ℝ) 1)

theorem joint_stick_cube_measurable (j : ℕ) : MeasurableSet (jointStickCube j) :=
  MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)

theorem joint_stick_cube_volume (j : ℕ) : volume (jointStickCube j)=1 := by
  rw [volume_pi,jointStickCube,Measure.pi_pi]
  simp [Real.volume_Icc]

theorem joint_stick_density_measurable (j : ℕ) :
    Measurable (fun p : ℝ × (Fin j → ℝ) => jointStickDensity univ p.1 p.2) := by
  unfold jointStickDensity
  have sm : Measurable (fun p : ℝ × (Fin j → ℝ) => ∑ i,p.2 i) :=
    Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp measurable_snd
  have pm : Measurable (fun p : ℝ × (Fin j → ℝ) => ∏ i,p.2 i) :=
    Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).comp measurable_snd
  exact Measurable.ite (measurableSet_lt sm measurable_fst) pm.inv measurable_const

/-- Uniform compact majorant, also allowing the x_i factor in the
selected-coordinate term of the weak recurrence. -/
theorem joint_stick_candidate_pointwise_cube (j : ℕ) (t c K : ℝ)
    (cp : 0<c) (tu : t≤1) (Kn : 0≤K) (f m : (Fin j → ℝ) → ℝ)
    (support : ∀ x, (∃ i : Fin j, x i<c) → f x=0) (bound : ∀ x, |f x|≤K)
    (mb : ∀ x∈jointStickCube j, |m x|≤1) (x : Fin j → ℝ) :
    |f x*m x*jointStickDensity univ t x|≤
      (jointStickCube j).indicator (fun _ => K*(c⁻¹)^j) x := by
  classical
  by_cases outside : ∃ i : Fin j, x i<c
  · rw [support x outside,zero_mul,zero_mul,abs_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _
  by_cases small : (∑ i,x i)<t
  · have le (i : Fin j) : c≤x i := le_of_not_gt (fun h => outside ⟨i,h⟩)
    have pos (i : Fin j) : 0<x i := cp.trans_le (le i)
    have cube : x∈jointStickCube j := by
      intro i _
      have l : x i≤∑ k,x k := single_le_sum (fun k _ => (pos k).le) (mem_univ i)
      exact ⟨(pos i).le,(l.trans small.le).trans tu⟩
    rw [Set.indicator_of_mem cube,jointStickDensity,if_pos small]
    have pr : c^j≤∏ i,x i := by
      have h := prod_le_prod (s := (univ : Finset (Fin j))) (fun _ _ => cp.le) (fun i _ => le i)
      simpa only [prod_const,card_univ,Fintype.card_fin] using h
    have pp : 0<∏ i,x i := prod_pos (fun i _ => pos i)
    have iv := (inv_le_inv₀ pp (pow_pos cp j)).mpr pr
    rw [← inv_pow] at iv
    rw [abs_mul,abs_mul,abs_of_pos (inv_pos.mpr pp)]
    have b : |f x| * |m x| ≤ K := by
      simpa only [mul_one] using mul_le_mul (bound x) (mb x cube) (abs_nonneg _) Kn
    exact mul_le_mul b iv (inv_nonneg.mpr pp.le) (by positivity)
  · rw [jointStickDensity,if_neg small,mul_zero,abs_zero]
    exact Set.indicator_nonneg (fun _ _ => by positivity) _

/-- Bounded-measurable simplex tests are integrable, even with an
additional probability-space parameter for the first-piece length. -/
theorem joint_stick_candidate_integrable_param {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (j : ℕ) (c K : ℝ)
    (cp : 0<c) (Kn : 0≤K) (t : Ω → ℝ) (tm : Measurable t) (tu : ∀ᵐ a ∂μ,t a≤1)
    (f m : (Fin j → ℝ) → ℝ) (fm : Measurable f) (mm : Measurable m)
    (support : ∀ x, (∃ i : Fin j, x i<c) → f x=0) (bound : ∀ x, |f x|≤K)
    (mb : ∀ x∈jointStickCube j, |m x|≤1) :
    Integrable (fun p : Ω × (Fin j → ℝ) =>
      f p.2*m p.2*jointStickDensity univ (t p.1) p.2) (μ.prod volume) := by
  let R : Set (Ω × (Fin j → ℝ)) := Set.univ ×ˢ jointStickCube j
  have rm : MeasurableSet R := MeasurableSet.univ.prod (joint_stick_cube_measurable j)
  have rv : (μ.prod volume) R ≠ (⊤ : ENNReal) := by
    dsimp only [R]
    rw [Measure.prod_prod,joint_stick_cube_volume,mul_one]
    exact measure_ne_top _ _
  let M := K*(c⁻¹)^j
  have bi : Integrable (R.indicator (fun _ => M)) (μ.prod volume) :=
    (integrable_indicator_iff rm).mpr ((integrableOn_const.mpr (Or.inr rv.lt_top)))
  refine bi.mono ?_ ?_
  · exact (((fm.comp measurable_snd).mul (mm.comp measurable_snd)).mul
      ((joint_stick_density_measurable j).comp
        ((tm.comp measurable_fst).prodMk measurable_snd))).aestronglyMeasurable
  · have tu' := (Measure.quasiMeasurePreserving_fst (μ := μ)
        (ν := (volume : Measure (Fin j → ℝ)))).ae tu
    filter_upwards [tu'] with p hp
    rw [Real.norm_eq_abs]
    have h := joint_stick_candidate_pointwise_cube j (t p.1) c K cp hp Kn f m support bound mb p.2
    exact h.trans (by
      by_cases cub : p.2∈jointStickCube j
      · have pr : p∈R := ⟨Set.mem_univ _,cub⟩
        rw [Set.indicator_of_mem cub,Set.indicator_of_mem pr]
        exact le_abs_self _
      · have pr : p∉R := fun hp => cub hp.2
        rw [Set.indicator_of_not_mem cub,Set.indicator_of_not_mem pr]
        exact norm_nonneg _)



/-- On a positive band the remaining candidate integration budgets
follow from the unit cube majorant. -/
theorem joint_stick_band_analytic (c : ℝ) (cp : 0<c) : JointStickBandAnalytic c := by
  classical
  have standalone (j : ℕ) (t K : ℝ) (tu : t≤1) (Kn : 0≤K)
      (f m : (Fin j → ℝ) → ℝ) (fm : Measurable f) (mm : Measurable m)
      (support : ∀ x, (∃ i : Fin j, x i<c) → f x=0) (bound : ∀ x, |f x|≤K)
      (mb : ∀ x∈jointStickCube j, |m x|≤1) :
      Integrable (fun x => f x*m x*jointStickDensity univ t x) ∧
      |∫ x, f x*m x*jointStickDensity univ t x|≤K*(c⁻¹)^j := by
    let B := K*(c⁻¹)^j
    let H := (jointStickCube j).indicator (fun _ => B)
    have hI : Integrable H := (integrable_indicator_iff (joint_stick_cube_measurable j)).mpr
      (integrableOn_const.mpr (Or.inr (by simp [joint_stick_cube_volume])))
    have hb (x : Fin j → ℝ) : |f x*m x*jointStickDensity univ t x|≤H x :=
      joint_stick_candidate_pointwise_cube j t c K cp tu Kn f m support bound mb x
    have gg : Measurable (fun x => f x*m x*jointStickDensity univ t x) :=
      (fm.mul mm).mul ((joint_stick_density_measurable j).comp
        (measurable_const.prodMk measurable_id))
    have i := hI.mono gg.aestronglyMeasurable (ae_of_all _ (fun x =>
      (hb x).trans (le_abs_self _)))
    refine ⟨i,abs_integral_le_integral_abs.trans ((integral_mono_ae i.abs hI
      (ae_of_all _ hb)).trans_eq ?_)⟩
    dsimp only [H]
    rw [integral_indicator (joint_stick_cube_measurable j),setIntegral_const,
      measureReal_def,joint_stick_cube_volume,ENNReal.toReal_one,one_smul]
  have skip (j : ℕ) (v K : ℝ) (hv : v≤1) (Kn : 0≤K)
      (f : (Fin j → ℝ) → ℝ) (fm : Measurable f)
      (support : ∀ x, (∃ i : Fin j, x i<c) → f x=0) (bound : ∀ x, |f x|≤K) :
      Integrable (fun p : ℝ × (Fin j → ℝ) => f p.2*jointStickDensity univ (v-p.1) p.2)
        ((volume.restrict (Set.Ioo 0 v)).prod volume) := by
    let μ := (volume : Measure ℝ).restrict (Set.Ioo 0 v)
    letI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioo]⟩
    have tu : ∀ᵐ a ∂μ,v-a≤1 := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo : MeasurableSet (Set.Ioo 0 v))]
        with a ha
      linarith [ha.1]
    have h := joint_stick_candidate_integrable_param μ j c K cp Kn (fun a => v-a)
      (measurable_const.sub measurable_id) tu f (fun _ => (1:ℝ)) fm measurable_const
      support bound (fun _ _ => by simp)
    simpa only [mul_one] using h
  constructor
  · intro j K f Kn fm support bound
    refine ⟨K*(c⁻¹)^j,by positivity,?_,?_⟩
    · intro t ht
      simpa only [jointStickCandidate,mul_one] using
        (standalone j t K ht.2.le Kn f (fun _ => (1:ℝ)) fm measurable_const
          support bound (fun _ _ => by simp)).2
    · intro t ht
      exact (skip j t K ht.2 Kn f fm support bound).integral_prod_left
  · intro j K f Kn fm support bound t ht
    refine ⟨skip (j+1) t K ht.2 Kn f fm support bound,fun i => ?_⟩
    apply (standalone (j+1) t K ht.2 Kn f (fun x => x i) fm (measurable_pi_apply i)
      support bound ?_).1
    intro x hx
    have pair : x i∈Set.Icc (0:ℝ) 1 := hx i (Set.mem_univ _)
    rw [abs_of_nonneg pair.1]
    exact pair.2

/-- §3, (4) for the actual infinite stick under every bounded Borel test
supported on the positive location band. -/
theorem joint_stick_actual_candidate (c : ℝ) (cp : 0<c) (cu : c≤1)
    (j : ℕ) (K : ℝ) (f : (Fin j → ℝ) → ℝ) (Kn : 0≤K)
    (fm : Measurable f) (support : ∀ x, (∃ i, x i<c) → f x=0)
    (bound : ∀ x, |f x|≤K) (t : ℝ) (ht : t∈Set.Ioc (0:ℝ) 1) :
    jointStickExpectation j t f=jointStickCandidate j t f :=
  joint_stick_actual_candidate_of_band c cp cu (joint_stick_band_analytic c cp)
    j K f Kn fm support bound t ht



/-- Average a test of original marked coordinates against conditionally
independent marks, extending by zero outside the original [c,1] band.
Clamping is used only to make the auxiliary kernel globally measurable. -/
def jointStickMarkedTest {c : ℝ} (cu : c≤1) (j : ℕ)
    (κ : ProbabilityTheory.Kernel (Set.Icc c 1) (Set.Icc (0:ℝ) 1))
    (F : (Fin j → JointActualRectangle c) → ℝ) (x : Fin j → ℝ) : ℝ :=
  let loc (a : ℝ) : Set.Icc c 1 :=
    ⟨max c (min 1 a),le_max_left _ _,max_le cu (min_le_left _ _)⟩
  let I := Set.univ.pi (fun _ : Fin j => Set.Icc c 1)
  I.indicator (fun x => ∫ w, F (fun i => (loc (x i),w i)) ∂Measure.pi (fun i => κ (loc (x i)))) x

/-- The selected conditional mark test is measurable, band-supported
and inherits the bound of its test on marks. -/
theorem joint_stick_marked_test_properties {c : ℝ} (cu : c≤1) (j : ℕ)
    (κ : ProbabilityTheory.Kernel (Set.Icc c 1) (Set.Icc (0:ℝ) 1))
    [ProbabilityTheory.IsMarkovKernel κ]
    (F : (Fin j → JointActualRectangle c) → ℝ) (K : ℝ) (Kn : 0≤K)
    (fm : Measurable F) (bound : ∀ x, |F x|≤K) :
    Measurable (jointStickMarkedTest cu j κ F) ∧
      (∀ x : Fin j → ℝ, (∃ i, x i<c) → jointStickMarkedTest cu j κ F x=0) ∧
      (∀ x, |jointStickMarkedTest cu j κ F x|≤K) := by
  classical
  let loc (a : ℝ) : Set.Icc c 1 :=
    ⟨max c (min 1 a),le_max_left _ _,max_le cu (min_le_left _ _)⟩
  have lm : Measurable loc :=
    (measurable_const.max (measurable_const.min measurable_id)).subtype_mk
  let I := Set.univ.pi (fun _ : Fin j => Set.Icc c 1)
  have Im : MeasurableSet I := MeasurableSet.pi Set.countable_univ (fun _ _ => measurableSet_Icc)
  let κ' (i : Fin j) := κ.comap (fun x : Fin j → ℝ => loc (x i)) (lm.comp (measurable_pi_apply i))
  let C := jointFiniteMarkKernel j κ'
  let eval (p : (Fin j → ℝ) × (Fin j → Set.Icc (0:ℝ) 1)) :=
    F (fun i => (loc (p.1 i),p.2 i))
  have em : Measurable eval := fm.comp (measurable_pi_iff.mpr (fun i =>
    (lm.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
      ((measurable_pi_apply i).comp measurable_snd)))
  have eq (x : Fin j → ℝ) :
      jointStickMarkedTest cu j κ F x = I.indicator (fun x => ∫ w, eval (x,w) ∂C x) x := by
    have H (y : Fin j → ℝ) : C y = Measure.pi (fun i => κ (loc (y i))) := by
      rw [show C=jointFiniteMarkKernel j κ' from rfl,joint_finite_mark_kernel_apply]
      rfl
    simp only [H,jointStickMarkedTest,I,eval,loc]
  have mm : Measurable (jointStickMarkedTest cu j κ F) := by
    rw [funext eq]
    exact (em.stronglyMeasurable.integral_kernel_prod_right' (κ := C)).measurable.indicator Im
  have supp (x : Fin j → ℝ) (hex : ∃ i, x i<c) : jointStickMarkedTest cu j κ F x=0 := by
    obtain ⟨i,hi⟩ := hex
    rw [eq,Set.indicator_of_not_mem]
    intro hx
    exact (not_le_of_gt hi) (hx i (Set.mem_univ _)).1
  have bn (x : Fin j → ℝ) : |jointStickMarkedTest cu j κ F x|≤K := by
    rw [eq]
    by_cases h : x∈I
    · rw [Set.indicator_of_mem h]
      have int : Integrable (fun w => eval (x,w)) (C x) :=
        (integrable_const K).mono ((em.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
          (ae_of_all _ (fun w => by simpa only [Real.norm_eq_abs,abs_of_nonneg Kn] using bound _))
      exact abs_integral_le_integral_abs.trans ((integral_mono_ae int.abs (integrable_const _)
        (ae_of_all _ (fun w => bound _))).trans_eq (by simp))
    · rw [Set.indicator_of_not_mem h,abs_zero]
      exact Kn
  exact ⟨mm,supp,bn⟩

/-- §3, (4) for each bounded Borel test on the original marked rectangle;
the integral is exactly the conditional-product marked test integral
against the simplex reciprocal density, with no law assumption. -/
theorem joint_stick_actual_candidate_marked {c : ℝ} (cp : 0<c) (cu : c≤1) (j : ℕ)
    (κ : ProbabilityTheory.Kernel (Set.Icc c 1) (Set.Icc (0:ℝ) 1))
    [ProbabilityTheory.IsMarkovKernel κ]
    (F : (Fin j → JointActualRectangle c) → ℝ) (K : ℝ) (Kn : 0≤K)
    (fm : Measurable F) (bound : ∀ x, |F x|≤K) :
    jointStickExpectation j 1 (jointStickMarkedTest cu j κ F) =
      ∫ x, jointStickMarkedTest cu j κ F x*jointStickDensity univ 1 x := by
  obtain ⟨mm,supp,bn⟩ := joint_stick_marked_test_properties cu j κ F K Kn fm bound
  exact joint_stick_actual_candidate c cp cu j K _ Kn mm supp bn 1 ⟨zero_lt_one,le_rfl⟩




end
end Erdos708
