import Erdos708.JointStickUniformRecursion
import Mathlib.Probability.ProductMeasure

namespace Erdos708
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section

/-- The projective limit of the independent uniform ratio marginals. -/
def jointStickInfiniteLaw : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ => jointStickUniform)

instance : IsProbabilityMeasure jointStickInfiniteLaw := by
  unfold jointStickInfiniteLaw
  infer_instance

theorem joint_stick_infinite_ae_uniform :
    ∀ᵐ u ∂jointStickInfiniteLaw, ∀ i, 0≤u i ∧ u i≤1 := by
  apply ae_all_iff.mpr
  intro i
  have box := Measure.infinitePi_pi (fun _ : ℕ => jointStickUniform)
    (s := {i}) (t := fun _ => Set.Ioo 0 1)
    (fun _ _ => measurableSet_Ioo)
  have bd : jointStickInfiniteLaw {u | u i ∈ Set.Ioo (0:ℝ) 1}=1 := by
    simpa [jointStickInfiniteLaw,Set.pi, jointStickUniform,Real.volume_Ioo] using box
  have aa : ∀ᵐ u ∂jointStickInfiniteLaw, u i ∈ Set.Ioo (0:ℝ) 1 :=
    (ae_iff_prob_eq_one (measurableSet_setOf.mp ((measurable_pi_apply i) measurableSet_Ioo))).mpr bd
  filter_upwards [aa] with u hu
  exact ⟨hu.1.le,hu.2.le⟩

/-- The infinite product has the stated iid finite-prefix marginals. -/
theorem joint_stick_infinite_prefix (n : ℕ) :
    jointStickInfiniteLaw.map (fun (u : ℕ → ℝ) (i : Fin n) => u i.val) =
      Measure.pi (fun _ : Fin n => jointStickUniform) := by
  classical
  let R := Finset.range n
  let e : (R : Type) ≃ Fin n :=
    { toFun := fun i => ⟨i.val,mem_range.mp i.property⟩
      invFun := fun i => ⟨i.val,mem_range.mpr i.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let P := MeasurableEquiv.piCongrLeft (fun _ : Fin n => ℝ) e
  have pre : (fun u : ℕ → ℝ => fun i : Fin n => u i.val) = P ∘ R.restrict := by
    funext u i
    rfl
  rw [pre,← Measure.map_map P.measurable (measurable_restrict R)]
  change (Measure.map R.restrict (Measure.infinitePi (fun _ : ℕ => jointStickUniform))).map P = _
  rw [Measure.infinitePi_map_restrict]
  exact (measurePreserving_piCongrLeft (μ := fun _ : Fin n => jointStickUniform) e).map_eq

/-- A deterministic fixed-c stick path has finitely many eligible
indices, without the need for an almost-sure convergence assertion. -/
theorem joint_stick_big_finite (t c : ℝ) (u : ℕ → ℝ) (tn : 0≤t) (cp : 0<c)
    (un : ∀ i, 0≤u i ∧ u i≤1) : {i | c≤jointStickPart t u i}.Finite := by
  classical
  by_contra inf
  obtain ⟨I,Is,Icard⟩ := Set.Infinite.exists_subset_card_eq inf (⌊t/c⌋₊+1)
  let n := I.sup id+1
  have sub : I⊆(range n).filter (fun i => c≤jointStickPart t u i) := by
    intro i hi
    have le : i≤I.sup id := le_sup (f := id) hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),Is hi⟩
  have r := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card sub)) cp.le).trans
    (joint_stick_truncated_rank t c u n tn un)
  rw [Icard,Nat.cast_add,Nat.cast_one] at r
  have f := Nat.lt_floor_add_one (t/c)
  have cpos := (div_lt_iff₀ cp).mp f
  exact (not_lt_of_ge r) (by rwa [mul_comm])

/-- All eligible pieces lie in one finite prefix. -/
theorem joint_stick_big_eventually_in_prefix (t c : ℝ) (u : ℕ → ℝ) (tn : 0≤t) (cp : 0<c)
    (un : ∀ i, 0≤u i ∧ u i≤1) :
    ∃ n : ℕ, ∀ i, c≤jointStickPart t u i → i<n := by
  obtain ⟨I,eq⟩ := (joint_stick_big_finite t c u tn cp un).exists_finset_coe
  refine ⟨I.sup id+1,fun i hi => Nat.lt_succ_of_le (le_sup (f := id) ?_)⟩
  change i ∈ (I : Set ℕ)
  rw [eq]
  exact hi



/-- Ordered prefix test. A marked test may be integrated against the
coordinatewise mark kernel first, giving a Borel test f of the locations. -/
def jointStickPrefixTest (j n : ℕ) (t : ℝ) (u : ℕ → ℝ)
    (f : (Fin j → ℝ) → ℝ) : ℝ :=
  ∑ q : Fin j ↪ Fin n, f (fun k => jointStickPart t u (q k))

/-- Once every eligible piece is in the n-prefix, increasing the prefix
changes no term of the fixed-c factorial test. -/
theorem joint_stick_prefix_test_stabilizes (j n m : ℕ) (t c : ℝ) (u : ℕ → ℝ)
    (f : (Fin j → ℝ) → ℝ) (nm : n≤m)
    (support : ∀ x : Fin j → ℝ, (∃ i, x i<c) → f x=0)
    (before : ∀ i, c≤jointStickPart t u i → i<n) :
    jointStickPrefixTest j m t u f=jointStickPrefixTest j n t u f := by
  classical
  let e : (Fin j ↪ Fin n) ↪ (Fin j ↪ Fin m) :=
    ⟨fun q => q.trans (Fin.castLEEmb nm),fun q r eq => by
      apply Function.Embedding.ext
      intro i
      exact (Fin.castLEEmb nm).injective (congrArg (fun q : Fin j ↪ Fin m => q i) eq)⟩
  let F (q : Fin j ↪ Fin m) := f (fun k => jointStickPart t u (q k))
  change (∑ q, F q) = _
  rw [← sum_subset (subset_univ (univ.map e)) (f := F) (by
    intro q _ qout
    apply support
    by_contra! h
    let r : Fin j ↪ Fin n :=
      ⟨fun k => ⟨(q k).val,before _ (h k)⟩,fun i k eq => q.injective (Fin.ext (congrArg (fun a : Fin n => a.val) eq))⟩
    apply qout
    refine mem_map.mpr ⟨r,mem_univ _,?_⟩
    apply Function.Embedding.ext
    intro i
    exact Fin.ext rfl)]
  rw [sum_map]
  rfl

/-- Limit of the finite factorial test along a full stick path. Its
almost-sure interpretation follows from prefix stabilization. -/
def jointStickInfiniteTest (j : ℕ) (t : ℝ) (u : ℕ → ℝ)
    (f : (Fin j → ℝ) → ℝ) : ℝ :=
  limUnder atTop (fun n => jointStickPrefixTest j n t u f)

theorem joint_stick_prefix_test_tendsto (j : ℕ) (t c : ℝ) (u : ℕ → ℝ)
    (f : (Fin j → ℝ) → ℝ) (tn : 0≤t) (cp : 0<c)
    (un : ∀ i, 0≤u i ∧ u i≤1)
    (support : ∀ x : Fin j → ℝ, (∃ i, x i<c) → f x=0) :
    Tendsto (fun n => jointStickPrefixTest j n t u f) atTop
      (𝓝 (jointStickInfiniteTest j t u f)) := by
  obtain ⟨N,hN⟩ := joint_stick_big_eventually_in_prefix t c u tn cp un
  have eq : (fun n => jointStickPrefixTest j n t u f) =ᶠ[atTop]
      (fun _ => jointStickPrefixTest j N t u f) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact joint_stick_prefix_test_stabilizes j N n t c u f hn support hN
  have h : Tendsto (fun n => jointStickPrefixTest j n t u f) atTop
      (𝓝 (jointStickPrefixTest j N t u f)) := tendsto_const_nhds.congr' eq.symm
  rw [jointStickInfiniteTest,h.limUnder_eq]
  exact h


/-- The order-j factorial test of a bounded test on the fixed band is
uniformly bounded by the j-th power of the actual finite rank. -/
theorem joint_stick_prefix_test_bound (j n : ℕ) (t c K : ℝ) (u : ℕ → ℝ)
    (f : (Fin j → ℝ) → ℝ) (tn : 0≤t) (cp : 0<c)
    (un : ∀ i, 0≤u i ∧ u i≤1) (Kn : 0≤K)
    (support : ∀ x : Fin j → ℝ, (∃ i, x i<c) → f x=0)
    (bound : ∀ x, |f x|≤K) :
    |jointStickPrefixTest j n t u f|≤K*(t/c)^j := by
  classical
  let Emb := Fin j ↪ Fin n
  let Good (q : Emb) := ∀ i, c≤jointStickPart t u (q i)
  let G := {q : Emb // Good q}
  let I := (range n).filter (fun i => c≤jointStickPart t u i)
  let F (q : Emb) := f (fun k => jointStickPart t u (q k))
  have eq : jointStickPrefixTest j n t u f = ∑ q : G, F q.val := by
    unfold jointStickPrefixTest
    have split : (∑ q : Emb, F q) = (∑ q : G, F q.val)+
        (∑ q : {q : Emb // ¬Good q}, F q.val) :=
      ((Fintype.sum_equiv (Equiv.sumCompl Good) _ F (fun _ => rfl)).symm).trans
        (Fintype.sum_sum_type _)
    change (∑ q : Emb, F q) = _
    rw [split,show (∑ q : {q : Emb // ¬Good q}, F q.val)=0 from
      sum_eq_zero (fun q _ => support _ (by
        have h := q.property
        dsimp only [Good] at h
        push_neg at h
        exact h)),add_zero]
  let g (q : G) (i : Fin j) : I :=
    ⟨(q.val i).val,mem_filter.mpr ⟨mem_range.mpr (q.val i).isLt,q.property i⟩⟩
  have gi : Function.Injective g := by
    intro q r eq
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact Fin.ext (congrArg (fun h : Fin j → I => (h i).val) eq)
  have hc : (Fintype.card G:ℝ)≤(I.card:ℝ)^j := by
    have h := Fintype.card_le_of_injective g gi
    rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_fin] at h
    exact_mod_cast h
  have rank := joint_stick_truncated_rank t c u n tn un
  have rc : (I.card:ℝ)≤t/c := (le_div_iff₀ cp).mpr (by simpa only [mul_comm] using rank)
  rw [eq,← Real.norm_eq_abs]
  calc
    _ ≤ ∑ q : G, ‖F q.val‖ := norm_sum_le _ _
    _ ≤ ∑ _q : G, K := sum_le_sum (fun q _ => by rw [Real.norm_eq_abs]; exact bound _)
    _ = K*(Fintype.card G:ℝ) := by simp [mul_comm]
    _ ≤ K*(I.card:ℝ)^j := mul_le_mul_of_nonneg_left hc Kn
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) rc _) Kn

theorem joint_stick_part_measurable (t : ℝ) (i : ℕ) :
    Measurable (fun u : ℕ → ℝ => jointStickPart t u i) := by
  unfold jointStickPart jointStickResidual
  exact ((measurable_const.mul (Finset.measurable_prod _ (fun j _ =>
    measurable_const.sub (measurable_pi_apply j)))).mul (measurable_pi_apply i))

theorem joint_stick_prefix_test_measurable (j n : ℕ) (t : ℝ) (f : (Fin j → ℝ) → ℝ)
    (fm : Measurable f) :
    Measurable (fun u : ℕ → ℝ => jointStickPrefixTest j n t u f) := by
  classical
  unfold jointStickPrefixTest
  exact Finset.measurable_sum _ (fun q _ =>
    fm.comp (measurable_pi_iff.mpr (fun k => joint_stick_part_measurable t (q k))))

/-- Dominated convergence for the actual infinite stick factorial test,
not a conditional claim about existence of its density. -/
theorem joint_stick_infinite_expectation_limit (j : ℕ) (t c K : ℝ)
    (f : (Fin j → ℝ) → ℝ) (tn : 0≤t) (cp : 0<c) (Kn : 0≤K) (fm : Measurable f)
    (support : ∀ x : Fin j → ℝ, (∃ i, x i<c) → f x=0)
    (bound : ∀ x, |f x|≤K) :
    Tendsto (fun n => ∫ u, jointStickPrefixTest j n t u f ∂jointStickInfiniteLaw) atTop
      (𝓝 (∫ u, jointStickInfiniteTest j t u f ∂jointStickInfiniteLaw)) := by
  apply tendsto_integral_of_dominated_convergence (fun _ => K*(t/c)^j)
  · exact fun n => (joint_stick_prefix_test_measurable j n t f fm).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    filter_upwards [joint_stick_infinite_ae_uniform] with u hu
    rw [Real.norm_eq_abs]
    exact joint_stick_prefix_test_bound j n t c K u f tn cp hu Kn support bound
  · filter_upwards [joint_stick_infinite_ae_uniform] with u hu
    exact joint_stick_prefix_test_tendsto j t c u f tn cp hu support


/-- Re-express a coordinate selected as the first part in product
coordinates. The f-weighted identity is global when f vanishes outside
the positive band. -/
theorem joint_stick_density_insert_weighted (j : ℕ) (i : Fin (j+1))
    (t c : ℝ) (cp : 0<c) (f : (Fin (j+1) → ℝ) → ℝ)
    (support : ∀ x : Fin (j+1) → ℝ, (∃ i, x i<c) → f x=0)
    (u : ℝ) (z : Fin j → ℝ) :
    let x := Fin.insertNth (α := fun _ => ℝ) i u z
    f x * jointStickDensity (Finset.univ : Finset (Fin j)) (t-u) z =
      Set.indicator (Set.Ioo 0 t)
        (fun _ => f x*u*jointStickDensity (Finset.univ : Finset (Fin (j+1))) t x) u := by
  classical
  intro x
  by_cases xs : ∃ k, x k<c
  · have eq := support x xs
    rw [eq]
    by_cases h : u∈Set.Ioo (0:ℝ) t <;> simp [h]
  have px (k : Fin (j+1)) : 0<x k :=
    cp.trans_le (le_of_not_gt (fun h => xs ⟨k,h⟩))
  have xu : x i=u := Fin.insertNth_apply_same (α := fun _ => ℝ) i u z
  have up : 0<u := xu ▸ px i
  have zpos (k : Fin j) : 0<z k := by
    have := px (i.succAbove k)
    simpa only [x,Fin.insertNth_apply_succAbove] using this
  have row : (∑ k, x k)=u+∑ k, z k := by
    rw [i.sum_univ_succAbove x,xu]
    simp only [x,Fin.insertNth_apply_succAbove]
  have col : (∏ k, x k)=u*∏ k, z k := by
    rw [i.prod_univ_succAbove x,xu]
    simp only [x,Fin.insertNth_apply_succAbove]
  by_cases ut : u<t
  · rw [Set.indicator_of_mem (show u∈Set.Ioo (0:ℝ) t from ⟨up,ut⟩)]
    unfold jointStickDensity
    have cmp : (∑ k,z k)<t-u ↔ (∑ k,x k)<t := by
      rw [row]
      constructor <;> intro h <;> linarith
    simp only [cmp,col]
    split_ifs with h
    · rw [mul_inv_rev]
      field_simp [up.ne', (prod_pos (fun (k : Fin j) _ => zpos k)).ne']
      ring
    · rw [mul_zero,mul_zero]
  · have zn : 0≤∑ k,z k := sum_nonneg (fun k _ => (zpos k).le)
    have h : ¬(∑ k,z k)<t-u := by linarith [le_of_not_gt ut]
    rw [Set.indicator_of_not_mem (fun hu : u∈Set.Ioo (0:ℝ) t => ut hu.2),
      jointStickDensity,if_neg h,mul_zero]



/-- Fubini form of one first-coordinate term in the candidate test
recursion. Its inserted coordinate is integrated only over (0,t). -/
theorem joint_stick_density_integral_insert (j : ℕ) (i : Fin (j+1))
    (t c : ℝ) (cp : 0<c) (f : (Fin (j+1) → ℝ) → ℝ)
    (support : ∀ x : Fin (j+1) → ℝ, (∃ i, x i<c) → f x=0)
    (int : Integrable (fun x => f x*x i*jointStickDensity univ t x)) :
    (∫ x, f x*x i*jointStickDensity univ t x) =
      ∫ u in Set.Ioo 0 t, ∫ z : Fin j → ℝ,
        f (Fin.insertNth (α := fun _ => ℝ) i u z)*jointStickDensity univ (t-u) z := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (j+1) => ℝ) i
  let G (x : Fin (j+1) → ℝ) := f x*x i*jointStickDensity univ t x
  have em := (volume_preserving_piFinSuccAbove (fun _ : Fin (j+1) => ℝ) i).symm
  have Gi : Integrable (G ∘ E.symm)
      ((volume : Measure ℝ).prod (volume : Measure (Fin j → ℝ))) := by
    exact (em.integrable_comp_emb E.symm.measurableEmbedding).mpr int
  have eq : (∫ y, (G ∘ E.symm) y ∂
      ((volume : Measure ℝ).prod (volume : Measure (Fin j → ℝ)))) = ∫ x, G x :=
    em.integral_comp E.symm.measurableEmbedding _
  change (∫ x, G x) = _
  rw [← eq,integral_prod _ Gi,← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  filter_upwards [] with u
  by_cases hu : u ∈ Set.Ioo 0 t
  · rw [Set.indicator_of_mem hu]
    apply integral_congr_ae
    filter_upwards [] with z
    have d := joint_stick_density_insert_weighted j i t c cp f support u z
    dsimp only at d
    rw [Set.indicator_of_mem hu] at d
    simpa only [Function.comp_apply,E,MeasurableEquiv.piFinSuccAbove_symm_apply,G,
      Fin.insertNthEquiv,Equiv.coe_fn_mk,Fin.insertNth_apply_same] using d.symm
  · rw [Set.indicator_of_not_mem hu]
    apply integral_eq_zero_of_ae
    filter_upwards [] with z
    have d := joint_stick_density_insert_weighted j i t c cp f support u z
    dsimp only at d
    rw [Set.indicator_of_not_mem hu] at d
    -- Outside (0,t) the upper-order term vanishes by the positive band
    -- and the strict simplex condition.
    let x := Fin.insertNth (α := fun _ => ℝ) i u z
    change f x*x i*jointStickDensity univ t x = 0
    by_cases xs : ∃ k, x k<c
    · simp [support x xs]
    have xip : 0<x i := cp.trans_le (le_of_not_gt (fun h => xs ⟨i,h⟩))
    have xu : x i=u := Fin.insertNth_apply_same (α := fun _ => ℝ) i u z
    have up : 0<u := xu ▸ xip
    have tu : t≤u := le_of_not_gt (fun h => hu ⟨up,h⟩)
    have le : u≤∑ k,x k := by
      rw [← xu]
      exact single_le_sum (fun k _ => cp.le.trans (le_of_not_gt (fun h => xs ⟨k,h⟩))) (mem_univ i)
    simp [jointStickDensity,not_lt_of_ge (tu.trans le)]



/-- Weak first-piece recursion for the exact proposed Lebesgue density,
against arbitrary tests supported on the positive location band. -/
theorem joint_stick_density_weak_recursion (j : ℕ) (t c : ℝ)
    (tp : 0<t) (cp : 0<c) (f : (Fin (j+1) → ℝ) → ℝ)
    (support : ∀ x : Fin (j+1) → ℝ, (∃ i, x i<c) → f x=0)
    (skipInt : Integrable (fun y : ℝ × (Fin (j+1) → ℝ) =>
      f y.2*jointStickDensity univ (t-y.1) y.2)
      ((volume.restrict (Set.Ioo 0 t)).prod volume))
    (takeInt : ∀ i : Fin (j+1), Integrable (fun x => f x*x i*jointStickDensity univ t x)) :
    ((∫ u in Set.Ioo 0 t, ∫ x : Fin (j+1) → ℝ, f x*jointStickDensity univ (t-u) x)
      +∑ i : Fin (j+1), ∫ u in Set.Ioo 0 t, ∫ z : Fin j → ℝ,
        f (Fin.insertNth (α := fun _ => ℝ) i u z)*jointStickDensity univ (t-u) z)/t =
      ∫ x : Fin (j+1) → ℝ, f x*jointStickDensity univ t x := by
  let G (x : Fin (j+1) → ℝ) := f x*jointStickDensity univ t x
  let S (x : Fin (j+1) → ℝ) := (t-∑ i,x i)*G x
  let T (i : Fin (j+1)) (x : Fin (j+1) → ℝ) := f x*x i*jointStickDensity univ t x
  let H (y : ℝ × (Fin (j+1) → ℝ)) := f y.2*jointStickDensity univ (t-y.1) y.2
  have intS : Integrable S := by
    have hi := skipInt.integral_prod_right
    apply hi.congr
    filter_upwards [] with x
    change (∫ u in Set.Ioo 0 t, f x*jointStickDensity univ (t-u) x) = S x
    rw [integral_const_mul]
    by_cases h : ∃ i, x i<c
    · simp [S,G,support x h]
    · have nn (i : Fin (j+1)) : 0≤x i := cp.le.trans (le_of_not_gt (fun z => h ⟨i,z⟩))
      rw [joint_stick_density_skip_integral univ t x (fun i _ => nn i)]
      dsimp [S,G]
      ring
  have se : (∫ u in Set.Ioo 0 t, ∫ x : Fin (j+1) → ℝ, f x*jointStickDensity univ (t-u) x) =
      ∫ x,S x := by
    calc
      _ = ∫ y, H y ∂((volume.restrict (Set.Ioo 0 t)).prod volume) :=
        (integral_prod H skipInt).symm
      _ = ∫ x, ∫ u in Set.Ioo 0 t, H (u,x) := integral_prod_symm H skipInt
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with x
        dsimp only [H]
        rw [integral_const_mul]
        by_cases h : ∃ i, x i<c
        · simp [S,G,support x h]
        · have nn (i : Fin (j+1)) : 0≤x i := cp.le.trans (le_of_not_gt (fun z => h ⟨i,z⟩))
          rw [joint_stick_density_skip_integral univ t x (fun i _ => nn i)]
          dsimp [S,G]
          ring
  have te (i : Fin (j+1)) : (∫ u in Set.Ioo 0 t, ∫ z : Fin j → ℝ,
      f (Fin.insertNth (α := fun _ => ℝ) i u z)*jointStickDensity univ (t-u) z) = ∫ x,T i x :=
    (joint_stick_density_integral_insert j i t c cp f support (takeInt i)).symm
  rw [se]
  simp_rw [te]
  rw [← integral_finset_sum univ (fun i _ => takeInt i),
    ← integral_add intS (integrable_finset_sum _ (fun i _ => takeInt i))]
  have expr (x : Fin (j+1) → ℝ) : S x+∑ i,T i x = t*G x := by
    have point (i : Fin (j+1)) : T i x=x i*G x := by dsimp [T,G]; ring
    simp_rw [point,← sum_mul]
    dsimp [S]
    ring
  change ((∫ x, S x+∑ i,T i x)/t) = ∫ x,G x
  simp_rw [expr]
  rw [integral_const_mul,mul_comm,mul_div_cancel_right₀ _ tp.ne']

set_option maxHeartbeats 650000 in
/-- Independent first uniform ratio and remaining infinite ratio sequence,
as an equality of genuine infinite product measures. -/
theorem joint_stick_infinite_head_tail :
    MeasurePreserving (fun p : ℝ × (ℕ → ℝ) => fun n =>
      Nat.casesOn n p.1 p.2)
      (jointStickUniform.prod jointStickInfiniteLaw) jointStickInfiniteLaw := by
  classical
  let cons (p : ℝ × (ℕ → ℝ)) (n : ℕ) : ℝ := Nat.casesOn n p.1 p.2
  have cm : Measurable cons := by
    apply measurable_pi_iff.mpr
    intro n
    cases n with
    | zero => exact measurable_fst
    | succ n => exact (measurable_pi_apply n).comp measurable_snd
  refine ⟨cm,?_⟩
  apply Measure.eq_infinitePi
  intro I A Am
  let R := (I.erase 0).preimage Nat.succ Nat.succ_injective.injOn
  let H := if 0∈I then A 0 else Set.univ
  have hm : MeasurableSet H := by
    by_cases h : 0∈I
    · simpa only [H,if_pos h] using Am 0 h
    · simp [H,h]
  have mm (k : ℕ) (hk : k∈R) : MeasurableSet (A (k+1)) := by
    have hs : Nat.succ k ∈ I.erase 0 := mem_preimage.mp hk
    exact Am _ (mem_of_mem_erase hs)
  have eq : cons ⁻¹' (↑I : Set ℕ).pi A =
      H ×ˢ (↑R : Set ℕ).pi (fun k => A (k+1)) := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_prod,mem_coe]
    constructor
    · intro h
      constructor
      · by_cases hi : 0∈I
        · simpa only [H,if_pos hi] using h 0 hi
        · simp [H,hi]
      · intro k hk
        have hs : Nat.succ k ∈ I.erase 0 := mem_preimage.mp hk
        exact h (k+1) (mem_of_mem_erase hs)
    · rintro ⟨h0,h⟩ n hn
      cases n with
      | zero => simpa only [H,if_pos hn] using h0
      | succ k => exact h k (mem_preimage.mpr (mem_erase.mpr ⟨Nat.succ_ne_zero _,hn⟩))
  have im : R.image Nat.succ=I.erase 0 := by
    ext k
    constructor
    · rintro hk
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hk
      exact mem_preimage.mp hq
    · intro hk
      cases k with
      | zero => exact False.elim (not_mem_erase _ _ hk)
      | succ k => exact mem_image.mpr ⟨k,mem_preimage.mpr hk,rfl⟩
  rw [Measure.map_apply cm,eq,Measure.prod_prod]
  change jointStickUniform H*(Measure.infinitePi (fun _ : ℕ => jointStickUniform))
    ((↑R : Set ℕ).pi fun k => A (k+1)) = _
  rw [Measure.infinitePi_pi _ mm]
  have ps : (∏ k ∈ R,jointStickUniform (A (k+1))) =
      ∏ k ∈ I.erase 0,jointStickUniform (A k) := by
    rw [← im,prod_image Nat.succ_injective.injOn]
  rw [ps]
  by_cases hh : 0∈I
  · rw [show H=A 0 from if_pos hh,mul_comm,prod_erase_mul _ _ hh]
  · simp [H,hh,erase_eq_of_not_mem hh]
  · exact MeasurableSet.pi I.finite_toSet.countable (fun k hk => Am k hk)



/-- Actual infinite pathwise recurrence: for fixed positive c all
terms stabilize, so the finite identity passes to its infinite limit. -/
theorem joint_stick_infinite_path_recursion
    (j : ℕ) (t c : ℝ) (u : ℕ → ℝ) (f : (Fin (j+1) → ℝ) → ℝ)
    (tn : 0≤t) (cp : 0<c) (rat : ∀ i, 0≤u i ∧ u i≤1)
    (support : ∀ x : Fin (j+1) → ℝ, (∃ i, x i<c) → f x=0) :
    jointStickInfiniteTest (j+1) t u f =
      jointStickInfiniteTest (j+1) (t*(1-u 0)) (fun k => u (k+1)) f+
      ∑ i : Fin (j+1), jointStickInfiniteTest j (t*(1-u 0)) (fun k => u (k+1))
        (fun z => f (Fin.insertNth (α := fun _ => ℝ) i (t*u 0) z)) := by
  let t' := t*(1-u 0)
  let u' : ℕ → ℝ := fun n => u (n+1)
  let g (i : Fin (j+1)) (z : Fin j → ℝ) :=
    f (Fin.insertNth (α := fun _ => ℝ) i (t*u 0) z)
  have tn' : 0≤t' := mul_nonneg tn (sub_nonneg.mpr (rat 0).2)
  have gn (i : Fin (j+1)) : ∀ z, (∃ k, z k<c) → g i z=0 := by
    intro z h
    obtain ⟨k,hk⟩ := h
    exact support _ ⟨i.succAbove k,by simpa only [Fin.insertNth_apply_succAbove] using hk⟩
  have full := joint_stick_prefix_test_tendsto (j+1) t c u f tn cp rat support
  have tail := joint_stick_prefix_test_tendsto (j+1) t' c u' f tn' cp (fun k => rat _) support
  have small (i : Fin (j+1)) := joint_stick_prefix_test_tendsto j t' c u' (g i)
    tn' cp (fun k => rat _) (gn i)
  have sum : Tendsto (fun n => ∑ i : Fin (j+1), jointStickPrefixTest j n t' u' (g i)) atTop
      (𝓝 (∑ i : Fin (j+1), jointStickInfiniteTest j t' u' (g i))) :=
    tendsto_finset_sum _ (fun i _ => small i)
  have shifted : Tendsto (fun n : ℕ => jointStickPrefixTest (j+1) (n+1) t u f) atTop
      (𝓝 (jointStickInfiniteTest (j+1) t u f)) :=
    full.comp (tendsto_add_atTop_nat 1)
  have same : (fun n : ℕ => jointStickPrefixTest (j+1) (n+1) t u f) =
      fun n => jointStickPrefixTest (j+1) n t' u' f +
        ∑ i : Fin (j+1), jointStickPrefixTest j n t' u' (g i) := by
    funext n
    exact joint_stick_path_factorial_recursion n j t u f
  rw [same] at shifted
  exact tendsto_nhds_unique shifted (tail.add sum)



/-- Parametric form of the fixed-band bound: the infinite factorial
test remains integrable when the residual length, path, and inserted
coordinate all depend on the probability-space point. -/
theorem joint_stick_infinite_test_integrable_param {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ]
    (j : ℕ) (T c K : ℝ) (t : Ω → ℝ) (u : Ω → ℕ → ℝ)
    (f : Ω × (Fin j → ℝ) → ℝ)
    (cp : 0<c) (Kn : 0≤K) (tm : Measurable t) (um : Measurable u) (fm : Measurable f)
    (tr : ∀ᵐ a ∂μ, 0≤t a ∧ t a≤T) (ur : ∀ᵐ a ∂μ, ∀ i, 0≤u a i ∧ u a i≤1)
    (support : ∀ a x, (∃ i : Fin j, x i<c) → f (a,x)=0)
    (bound : ∀ a x, |f (a,x)|≤K) :
    Integrable (fun a => jointStickInfiniteTest j (t a) (u a) (fun x => f (a,x))) μ := by
  classical
  let G (n : ℕ) (a : Ω) := jointStickPrefixTest j n (t a) (u a) (fun x => f (a,x))
  let lim (a : Ω) := jointStickInfiniteTest j (t a) (u a) (fun x => f (a,x))
  have aq : ∀ᵐ a ∂μ, Tendsto (fun n => G n a) atTop (𝓝 (lim a)) := by
    filter_upwards [tr,ur] with a ht hu
    exact joint_stick_prefix_test_tendsto j (t a) c (u a) _ ht.1 cp hu (support a)
  have gm (n : ℕ) : Measurable (G n) := by
    have pe (i : ℕ) : Measurable (fun a => jointStickPart (t a) (u a) i) := by
      unfold jointStickPart jointStickResidual
      exact ((tm.mul (Finset.measurable_prod _ (fun k _ =>
        measurable_const.sub ((measurable_pi_apply k).comp um)))).mul
          ((measurable_pi_apply i).comp um))
    unfold G jointStickPrefixTest
    exact Finset.measurable_sum _ (fun q _ => fm.comp (measurable_id.prodMk
      (measurable_pi_iff.mpr (fun k => pe (q k)))))
  have lm := aestronglyMeasurable_of_tendsto_ae atTop (fun n => (gm n).aestronglyMeasurable) aq
  refine (integrable_const (K*(T/c)^j)).mono lm ?_
  filter_upwards [tr,ur,aq] with a ht hu limt
  rw [Real.norm_eq_abs]
  have ltend : Tendsto (fun n => |G n a|) atTop (𝓝 |lim a|) := continuous_abs.continuousAt.tendsto.comp limt
  refine le_of_tendsto ltend (Eventually.of_forall (fun n => ?_))
  have h := joint_stick_prefix_test_bound j n (t a) c K (u a) _ ht.1 cp hu Kn (support a) (bound a)
  have d := div_le_div_of_nonneg_right ht.2 cp.le
  have b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg ht.1 cp.le) d j) Kn
  exact h.trans (b.trans (le_abs_self _))



/-- Infinite expected factorial test, with location tests understood to
be zero off the fixed positive band. -/
def jointStickExpectation (j : ℕ) (t : ℝ) (f : (Fin j → ℝ) → ℝ) : ℝ :=
  ∫ u, jointStickInfiniteTest j t u f ∂jointStickInfiniteLaw

/-- §3: integrate the actual infinite first-piece recurrence using the
genuine product law, before the linear change from v to absolute length. -/
theorem joint_stick_infinite_expectation_recursion
    (j : ℕ) (t c K : ℝ) (f : (Fin (j+1) → ℝ) → ℝ)
    (tn : 0≤t) (cp : 0<c) (Kn : 0≤K) (fm : Measurable f)
    (support : ∀ x : Fin (j+1) → ℝ, (∃ i, x i<c) → f x=0)
    (bound : ∀ x, |f x|≤K) :
    jointStickExpectation (j+1) t f =
      (∫ v, jointStickExpectation (j+1) (t*(1-v)) f ∂jointStickUniform)+
      ∑ i : Fin (j+1), ∫ v,
        jointStickExpectation j (t*(1-v))
          (fun z => f (Fin.insertNth (α := fun _ => ℝ) i (t*v) z))
        ∂jointStickUniform := by
  classical
  let Ω := ℝ × (ℕ → ℝ)
  let μ := jointStickUniform.prod jointStickInfiniteLaw
  let cons (p : Ω) (n : ℕ) : ℝ := Nat.casesOn n p.1 p.2
  let t' (p : Ω) := t*(1-p.1)
  let H (u : ℕ → ℝ) := jointStickInfiniteTest (j+1) t u f
  let F (p : Ω) := jointStickInfiniteTest (j+1) (t' p) p.2 f
  let g (i : Fin (j+1)) (p : Ω × (Fin j → ℝ)) :=
    f (Fin.insertNth (α := fun _ => ℝ) i (t*p.1.1) p.2)
  let G (i : Fin (j+1)) (p : Ω) :=
    jointStickInfiniteTest j (t' p) p.2 (fun z => g i (p,z))
  have vm : ∀ᵐ v ∂jointStickUniform, 0≤v ∧ v≤1 := by
    have q : ∀ᵐ v ∂jointStickUniform, v∈Set.Ioo (0:ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioo
    filter_upwards [q] with _ h
    exact ⟨h.1.le,h.2.le⟩
  have va : ∀ᵐ p ∂μ, 0≤p.1 ∧ p.1≤1 :=
    (Measure.quasiMeasurePreserving_fst (μ := jointStickUniform) (ν := jointStickInfiniteLaw)).ae vm
  have ua : ∀ᵐ p ∂μ, ∀ i, 0≤p.2 i ∧ p.2 i≤1 :=
    (Measure.quasiMeasurePreserving_snd (μ := jointStickUniform) (ν := jointStickInfiniteLaw)).ae
      joint_stick_infinite_ae_uniform
  have tr : ∀ᵐ p ∂μ, 0≤t' p ∧ t' p≤t := by
    filter_upwards [va] with p hp
    exact ⟨mul_nonneg tn (sub_nonneg.mpr hp.2),
      (mul_le_mul_of_nonneg_left (by linarith [hp.1] : 1-p.1≤1) tn).trans_eq (mul_one _)⟩
  have tm : Measurable t' := measurable_const.mul (measurable_const.sub measurable_fst)
  have HI : Integrable H jointStickInfiniteLaw :=
    joint_stick_infinite_test_integrable_param jointStickInfiniteLaw (j+1) t c K
      (fun _ => t) id (fun p => f p.2) cp Kn measurable_const measurable_id
      (fm.comp measurable_snd) (ae_of_all _ (fun _ => ⟨tn,le_rfl⟩))
      joint_stick_infinite_ae_uniform (fun _ => support) (fun _ => bound)
  have FI : Integrable F μ := joint_stick_infinite_test_integrable_param μ (j+1) t c K
    t' Prod.snd (fun p => f p.2) cp Kn tm measurable_snd (fm.comp measurable_snd)
    tr ua (fun _ => support) (fun _ => bound)
  have gsupport (i : Fin (j+1)) (p : Ω) (z : Fin j → ℝ) (h : ∃ k, z k<c) : g i (p,z)=0 := by
    obtain ⟨k,hk⟩ := h
    apply support
    exact ⟨i.succAbove k,by simpa only [Fin.insertNth_apply_succAbove] using hk⟩
  have gi (i : Fin (j+1)) : Measurable (g i) := by
    apply fm.comp
    apply measurable_pi_iff.mpr
    intro k
    by_cases h : k=i
    · subst k
      simp only [Fin.insertNth_apply_same]
      exact measurable_const.mul (measurable_fst.comp measurable_fst)
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
      simp only [Fin.insertNth_apply_succAbove]
      exact (measurable_pi_apply l).comp measurable_snd
  have GI (i : Fin (j+1)) : Integrable (G i) μ := joint_stick_infinite_test_integrable_param μ j t c K
    t' Prod.snd (g i) cp Kn tm measurable_snd (gi i)
    tr ua (gsupport i) (fun _ _ => bound _)
  have em := joint_stick_infinite_head_tail
  have em' : MeasurePreserving cons μ jointStickInfiniteLaw := em
  have eq : (∫ u,H u ∂jointStickInfiniteLaw) = ∫ p,H (cons p) ∂μ := by
    rw [← em'.map_eq]
    exact integral_map em'.measurable.aemeasurable (em'.map_eq.symm ▸ HI.aestronglyMeasurable)
  have pe : (fun p => H (cons p)) =ᵐ[μ] (fun p => F p+∑ i,G i p) := by
    filter_upwards [va,ua] with p hv hw
    have hr (n : ℕ) : 0≤cons p n ∧ cons p n≤1 := by
      cases n with
      | zero => exact hv
      | succ n => exact hw n
    exact joint_stick_infinite_path_recursion j t c (cons p) f tn cp hr support
  change (∫ u,H u ∂jointStickInfiniteLaw) = _
  rw [eq,integral_congr_ae pe,integral_add FI (integrable_finset_sum _ (fun i _ => GI i)),
    integral_finset_sum _ (fun i _ => GI i),integral_prod F FI]
  congr 1
  apply sum_congr rfl
  intro i _
  exact integral_prod (G i) (GI i)

end
end Erdos708
