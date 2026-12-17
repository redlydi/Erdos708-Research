import Erdos708.JointActualFactorial

namespace Erdos708
open Finset MeasureTheory Filter
open scoped Topology
noncomputable section

/-- §3, (4): the proposed unmarked factorial density on a stick of
remaining length t. Indices label ordered distinct parts. -/
def jointStickDensity {ι : Type*} (I : Finset ι) (t : ℝ) (x : ι → ℝ) : ℝ :=
  if I.sum x < t then (I.prod x)⁻¹ else 0

/-- Length scaling cancels the proposed density's Jacobian exactly. -/
theorem joint_stick_density_scaling {ι : Type*} (I : Finset ι) (t : ℝ)
    (x : ι → ℝ) (tp : 0 < t) :
    jointStickDensity I 1 (fun i => x i/t) * (t^I.card)⁻¹ =
      jointStickDensity I t x := by
  classical
  have cmp : (∑ i ∈ I, x i/t) < 1 ↔ I.sum x < t := by
    rw [← sum_div,div_lt_iff₀ tp,one_mul]
  have prod : (∏ i ∈ I, x i/t) = I.prod x/t^I.card := by
    rw [prod_div_distrib,prod_const]
  unfold jointStickDensity
  simp only [cmp,prod]
  split_ifs with h
  · rw [div_eq_mul_inv,mul_inv_rev,inv_inv,mul_comm (t^I.card),mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ tp.ne'),mul_one]
  · simp

/-- Lebesgue integral for the route where the first uniform part is
not one of the selected coordinates. -/
theorem joint_stick_density_skip_integral {ι : Type*} (I : Finset ι) (t : ℝ)
    (x : ι → ℝ) (hn : ∀ i ∈ I, 0 ≤ x i) :
    (∫ u in Set.Ioo 0 t, jointStickDensity I (t-u) x) =
      (t-I.sum x) * jointStickDensity I t x := by
  classical
  let s := I.sum x
  let P := (I.prod x)⁻¹
  have sn : 0 ≤ s := sum_nonneg hn
  have eq (u : ℝ) : jointStickDensity I (t-u) x =
      (Set.Iio (t-s)).indicator (fun _ => P) u := by
    unfold jointStickDensity
    rw [Set.indicator]
    have cmp : I.sum x < t-u ↔ u ∈ Set.Iio (t-s) := by
      change s<t-u ↔ u<t-s
      constructor <;> intro h <;> linarith
    simp only [cmp,P]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Iio,Measure.restrict_restrict measurableSet_Iio]
  have sets : Set.Iio (t-s) ∩ Set.Ioo 0 t = Set.Ioo 0 (t-s) := by
    ext v
    simp only [Set.mem_inter_iff,Set.mem_Iio,Set.mem_Ioo]
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,by linarith [h.2]⟩
  rw [sets,setIntegral_const,measureReal_def,Real.volume_Ioo,sub_zero,ENNReal.toReal_ofReal',
    smul_eq_mul]
  by_cases hs : s<t
  · change max (t-s) 0*P = _
    rw [max_eq_left (sub_nonneg.mpr hs.le), jointStickDensity,if_pos hs]
  · change max (t-s) 0*P = _
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hs)),jointStickDensity,if_neg hs,zero_mul,mul_zero]

/-- Selecting a marked index as the first part removes its one reciprocal
factor and reduces the residual stick length by its coordinate. -/
theorem joint_stick_density_take_coordinate {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (t : ℝ) (x : ι → ℝ) (i : ι)
    (hi : i ∈ I) (hp : 0 < x i) :
    jointStickDensity (I.erase i) (t-x i) x = x i*jointStickDensity I t x := by
  have es : (I.erase i).sum x + x i = I.sum x := sum_erase_add _ _ hi
  have epr : (I.erase i).prod x * x i = I.prod x := prod_erase_mul _ _ hi
  have cmp : (I.erase i).sum x < t-x i ↔ I.sum x < t := by
    rw [← es]
    constructor <;> intro h <;> linarith
  unfold jointStickDensity
  simp only [cmp]
  split_ifs with h
  · rw [← epr,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  · rw [mul_zero]

/-- §3, (4): the unmarked candidate satisfies the first-uniform-piece
factorial recursion, including the empty coordinate list. -/
theorem joint_stick_density_recursion {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (t : ℝ) (x : ι → ℝ) (tp : 0<t)
    (hx : ∀ i∈I, 0<x i) :
    ((∫ u in Set.Ioo 0 t, jointStickDensity I (t-u) x)+
      ∑ i ∈ I, jointStickDensity (I.erase i) (t-x i) x)/t =
    jointStickDensity I t x := by
  rw [joint_stick_density_skip_integral I t x (fun i hi => (hx i hi).le)]
  have sum : (∑ i ∈ I, jointStickDensity (I.erase i) (t-x i) x) =
      I.sum x*jointStickDensity I t x := by
    rw [sum_mul]
    exact sum_congr rfl fun i hi => joint_stick_density_take_coordinate I t x i hi (hx i hi)
  rw [sum,← add_mul,sub_add_cancel,mul_comm,mul_div_cancel_right₀ _ tp.ne']



/-- §3: the remainder-only recursion has no bounded nonzero solution
supported above a fixed positive coordinate cutoff. Iterating the uniform
factor (1-c) is the same vanishing-tail argument as the report. -/
theorem joint_stick_residual_recursion_unique (g : ℝ → ℝ) (c K : ℝ)
    (cp : 0<c) (cu : c≤1) (Kn : 0≤K)
    (cut : ∀ t<c, g t=0)
    (bound : ∀ t∈Set.Ioo (0:ℝ) 1, |g t|≤K)
    (int : ∀ t∈Set.Ioc (0:ℝ) 1, IntegrableOn (fun u => g (t-u)) (Set.Ioo 0 t))
    (rec : ∀ t∈Set.Ioc (0:ℝ) 1, g t=(∫ u in Set.Ioo 0 t, g (t-u))/t) :
    ∀ t∈Set.Ioc (0:ℝ) 1, g t=0 := by
  let step := 1-c
  have st0 : 0≤step := sub_nonneg.mpr cu
  have st1 : step<1 := by dsimp [step]; linarith
  have improve (B : ℝ) (Bn : 0≤B)
      (hyp : ∀ t∈Set.Ioo (0:ℝ) 1, |g t|≤B) (t : ℝ) (ht : t∈Set.Ioc (0:ℝ) 1) :
      |g t|≤B*step := by
    obtain ⟨tp,t1⟩ := ht
    by_cases tc : t<c
    · simp [cut _ tc,mul_nonneg Bn st0]
    let J := Set.Ioo (0:ℝ) t
    let L := Set.Iic (t-c)
    let f (u : ℝ) := g (t-u)
    let h (u : ℝ) := L.indicator (fun _ => B) u
    have fs : IntegrableOn f J := int t ⟨tp,t1⟩
    have hs : IntegrableOn h J := by
      exact ((integrable_const B (μ := volume.restrict J)).indicator measurableSet_Iic)
    have point (u : ℝ) (hu : u∈J) : |f u|≤h u := by
      by_cases hl : u∈L
      · rw [show h u=B from Set.indicator_of_mem hl _]
        exact hyp (t-u) ⟨sub_pos.mpr hu.2,by linarith [hu.1]⟩
      · have uc : t-u<c := by
          change ¬u≤t-c at hl
          linarith [lt_of_not_ge hl]
        simp [f,cut _ uc,h,Set.indicator_of_not_mem hl]
    have absle : |∫ u in J, f u| ≤ ∫ u in J, h u :=
      abs_integral_le_integral_abs.trans
        (integral_mono_ae fs.abs hs (ae_restrict_iff' measurableSet_Ioo |>.mpr
          (Filter.Eventually.of_forall point)))
    have span : (∫ u in J, h u) = (t-c)*B := by
      dsimp only [h,L,J]
      rw [integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
      have eq : Set.Iic (t-c)∩Set.Ioo 0 t=Set.Ioc 0 (t-c) := by
        ext u
        simp only [Set.mem_inter_iff,Set.mem_Iic,Set.mem_Ioo,Set.mem_Ioc]
        exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,by linarith [h.2]⟩⟩
      rw [eq,setIntegral_const,measureReal_def,Real.volume_Ioc,sub_zero,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_not_gt tc)),smul_eq_mul]
    rw [span] at absle
    rw [rec t ⟨tp,t1⟩,abs_div,abs_of_pos tp]
    apply (div_le_iff₀ tp).mpr
    have b : t-c≤t*step := by
      dsimp [step]
      nlinarith only [mul_nonneg cp.le (sub_nonneg.mpr t1)]
    exact absle.trans ((mul_le_mul_of_nonneg_right b Bn).trans_eq (by ring))
  have it (n : ℕ) (t : ℝ) (ht : t∈Set.Ioo (0:ℝ) 1) : |g t|≤K*step^n := by
    induction n generalizing t with
    | zero => simpa using bound t ht
    | succ n ih =>
      rw [pow_succ,← mul_assoc]
      exact improve _ (by positivity) ih t ⟨ht.1,ht.2.le⟩
  intro t ht
  have it' (n : ℕ) : |g t|≤K*step^(n+1) := by
    rw [pow_succ,← mul_assoc]
    exact improve _ (by positivity) (it n) t ht
  have htend : Tendsto (fun n : ℕ => K*step^(n+1)) atTop (𝓝 0) := by
    have lim := tendsto_pow_atTop_nhds_zero_of_lt_one st0 st1
    have ll : Tendsto (fun n : ℕ => (K*step)*step^n) atTop (𝓝 ((K*step)*0)) := tendsto_const_nhds.mul lim
    simpa only [mul_zero,pow_succ,mul_assoc,mul_comm step (step^_)] using ll
  have := ge_of_tendsto htend (Filter.Eventually.of_forall it')
  exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))


/-- §3, (4): a bounded density version of the first-piece recursion
determines each factorial order on the fixed positive coordinate band.
This does not assume that the actual stick-breaking law already has a
density. -/
theorem joint_stick_density_unique_on_band {ι : Type*} [DecidableEq ι]
    (F : Finset ι → ℝ → ℝ) (x : ι → ℝ) (c : ℝ) (cp : 0<c) (cu : c≤1)
    (hx : ∀ i, c≤x i)
    (initial : ∀ t∈Set.Ioo (0:ℝ) 1, F ∅ t=1)
    (cut : ∀ I : Finset ι, I.Nonempty → ∀ t<c, F I t=0)
    (bounded : ∀ I : Finset ι, ∃ K : ℝ, 0≤K ∧ ∀ t∈Set.Ioo (0:ℝ) 1, |F I t|≤K)
    (int : ∀ I : Finset ι, ∀ t∈Set.Ioc (0:ℝ) 1,
      IntegrableOn (fun u => F I (t-u)) (Set.Ioo 0 t))
    (rec : ∀ I : Finset ι, I.Nonempty → ∀ t∈Set.Ioc (0:ℝ) 1,
      F I t=((∫ u in Set.Ioo 0 t, F I (t-u))+
        (∑ i∈I, if 0<t-x i then F (I.erase i) (t-x i) else 0))/t) :
    ∀ I : Finset ι, I.Nonempty → ∀ t∈Set.Ioc (0:ℝ) 1, F I t=jointStickDensity I t x := by
  classical
  have xpos (i : ι) := cp.trans_le (hx i)
  have zero (I : Finset ι) (t : ℝ) (hle : t≤0) : jointStickDensity I t x=0 := by
    have sn : 0≤I.sum x := sum_nonneg (fun i _ => (xpos i).le)
    exact if_neg (not_lt_of_ge (hle.trans sn))
  have di (I : Finset ι) (t : ℝ) :
      IntegrableOn (fun u => jointStickDensity I (t-u) x) (Set.Ioo 0 t) := by
    let P := (I.prod x)⁻¹
    have eq (u : ℝ) : jointStickDensity I (t-u) x =
        (Set.Iio (t-I.sum x)).indicator (fun _ => P) u := by
      have cmp : I.sum x < t-u ↔ u ∈ Set.Iio (t-I.sum x) := by
        change I.sum x<t-u ↔ u<t-I.sum x
        constructor <;> intro h <;> linarith
      simp only [jointStickDensity,Set.indicator,cmp,P]
    simp_rw [eq]
    exact (integrable_const P (μ := volume.restrict (Set.Ioo 0 t))).indicator measurableSet_Iio
  intro I
  induction I using Finset.strongInduction with
  | H I ih =>
    intro ine
    let f (t : ℝ) := F I t-jointStickDensity I t x
    have fcut (t : ℝ) (ht : t<c) : f t=0 := by
      have nne := ine
      obtain ⟨i,hi⟩ := nne
      have size : c≤I.sum x := (hx i).trans (single_le_sum (fun j _ => (xpos j).le) hi)
      simp [f,cut I ine t ht,jointStickDensity, not_lt_of_ge (ht.le.trans size)]
    obtain ⟨K,Kn,hK⟩ := bounded I
    have fb (t : ℝ) (ht : t∈Set.Ioo (0:ℝ) 1) : |f t|≤K+|(I.prod x)⁻¹| := by
      have hab : |f t| ≤ |F I t|+|jointStickDensity I t x| := by
        simpa only [f,sub_eq_add_neg,abs_neg] using abs_add_le (F I t) (-jointStickDensity I t x)
      apply hab.trans
      apply add_le_add (hK t ht)
      by_cases h : I.sum x < t
      · simp [jointStickDensity,h]
      · simp [jointStickDensity,h]
    have fi (t : ℝ) (ht : t∈Set.Ioc (0:ℝ) 1) :
        IntegrableOn (fun u => f (t-u)) (Set.Ioo 0 t) :=
      (int I t ht).sub (di I t)
    have fr (t : ℝ) (ht : t∈Set.Ioc (0:ℝ) 1) :
        f t=(∫ u in Set.Ioo 0 t, f (t-u))/t := by
      have same : (∑ i∈I, if 0<t-x i then F (I.erase i) (t-x i) else 0) =
          ∑ i∈I, jointStickDensity (I.erase i) (t-x i) x := by
        apply sum_congr rfl
        intro i hi
        by_cases tp : 0<t-x i
        · rw [if_pos tp]
          have tf : t-x i<1 := by linarith [ht.2,xpos i]
          by_cases h : (I.erase i).Nonempty
          · exact ih _ (erase_ssubset hi) h _ ⟨tp,tf.le⟩
          · rw [not_nonempty_iff_eq_empty.mp h, initial _ ⟨tp,tf⟩]
            simp [jointStickDensity,tp]
        · rw [if_neg tp,zero _ _ (le_of_not_gt tp)]
      have dr := joint_stick_density_recursion I t x ht.1 (fun i _ => xpos i)
      dsimp only [f]
      rw [rec I ine t ht, same,← dr]
      have fi' := (int I t ht)
      have di' := di I t
      rw [integral_sub fi' di']
      ring
    intro t ht
    exact sub_eq_zero.mp
      (joint_stick_residual_recursion_unique f c _ cp cu (by positivity) fcut fb fi fr t ht)



/-- Actual sequential uniform breaking, on each deterministic realization
of the splitting ratios. -/
def jointStickResidual (t : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  t * ∏ i ∈ range n, (1-u i)

/-- The n-th broken piece uses the residual *before* that break. -/
def jointStickPart (t : ℝ) (u : ℕ → ℝ) (n : ℕ) : ℝ :=
  jointStickResidual t u n * u n

theorem joint_stick_residual_succ (t : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    jointStickResidual t u (n+1)=jointStickResidual t u n*(1-u n) := by
  simp only [jointStickResidual,prod_range_succ,mul_assoc]

theorem joint_stick_parts_shift (t : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    jointStickPart t u (n+1)=jointStickPart (t*(1-u 0)) (fun k => u (k+1)) n := by
  have res : jointStickResidual t u (n+1)=
      jointStickResidual (t*(1-u 0)) (fun k => u (k+1)) n := by
    induction n with
    | zero => simp [joint_stick_residual_succ,jointStickResidual]
    | succ n ih => rw [joint_stick_residual_succ t u (n+1),
      joint_stick_residual_succ (t*(1-u 0)) (fun k => u (k+1)) n,ih]
  simp only [jointStickPart,res]

/-- Every finite initial segment plus its actual remainder has mass t. -/
theorem joint_stick_mass_conservation (t : ℝ) (u : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, jointStickPart t u i)+jointStickResidual t u n=t := by
  induction n with
  | zero => simp [jointStickResidual]
  | succ n ih =>
    rw [sum_range_succ,joint_stick_residual_succ,jointStickPart]
    linarith only [ih,show jointStickResidual t u n*u n+
      jointStickResidual t u n*(1-u n)=jointStickResidual t u n by ring]

/-- Fixed-c configurations have uniformly bounded rank, even before
proving that the residual converges almost surely to zero. -/
theorem joint_stick_truncated_rank (t c : ℝ) (u : ℕ → ℝ) (n : ℕ)
    (tn : 0≤t) (un : ∀ i, 0≤u i ∧ u i≤1) :
    c*(((range n).filter (fun i => c≤jointStickPart t u i)).card:ℝ)≤t := by
  classical
  have rn (i : ℕ) : 0≤jointStickResidual t u i :=
    mul_nonneg tn (prod_nonneg (fun j _ => sub_nonneg.mpr (un j).2))
  have pn (i : ℕ) : 0≤jointStickPart t u i :=
    mul_nonneg (rn i) (un i).1
  let I := (range n).filter (fun i => c≤jointStickPart t u i)
  calc
    _ = ∑ _i ∈ I, c := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ I, jointStickPart t u i :=
      sum_le_sum (fun i hi => (mem_filter.mp hi).2)
    _ ≤ ∑ i ∈ range n, jointStickPart t u i :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => pn i)
    _ ≤ t := by linarith [joint_stick_mass_conservation t u n,rn n]




/-- Ordered injections whose image avoids the first piece are exactly
ordered injections into the remaining index set. -/
def jointStickAvoidFirstEquiv (j n : ℕ) :
    {q : Fin j ↪ Fin (n+1) // ∀ i, q i ≠ 0} ≃ (Fin j ↪ Fin n) where
  toFun := fun q =>
    ⟨fun i => (q.val i).pred (q.property i), fun i k eq => q.val.injective
      (by have hh := congrArg Fin.succ eq; simpa only [Fin.succ_pred] using hh)⟩
  invFun := fun q => ⟨⟨fun i => (q i).succ, fun i k eq => q.injective (Fin.succ_injective _ eq)⟩,
    fun i => Fin.succ_ne_zero (q i)⟩
  left_inv := by
    intro q
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact Fin.succ_pred _ (q.property i)
  right_inv := by
    intro q
    apply Function.Embedding.ext
    intro i
    change ((q i).succ.pred (Fin.succ_ne_zero (q i)))=q i
    exact Fin.pred_succ _

/-- If an ordered selection uses piece zero at coordinate i, removing that
coordinate gives an arbitrary ordered injection into the remaining pieces. -/
def jointStickUseFirstEquiv (j n : ℕ) (i : Fin (j+1)) :
    {q : Fin (j+1) ↪ Fin (n+1) // q i=0} ≃ (Fin j ↪ Fin n) := by
  let nz (q : {q : Fin (j+1) ↪ Fin (n+1) // q i=0}) (a : Fin j) : q.val (i.succAbove a)≠0 :=
    fun h => Fin.succAbove_ne i a (q.val.injective (h.trans q.property.symm))
  let forward (q : {q : Fin (j+1) ↪ Fin (n+1) // q i=0}) : Fin j ↪ Fin n :=
    ⟨fun a => (q.val (i.succAbove a)).pred (nz q a),
      fun a b eq => i.succAbove_right_injective (q.val.injective
        (by have h := congrArg Fin.succ eq; simpa only [Fin.succ_pred] using h))⟩
  let back (q : Fin j ↪ Fin n) : {q : Fin (j+1) ↪ Fin (n+1) // q i=0} := by
    let f := Fin.insertNth (α := fun _ => Fin (n+1)) i (0 : Fin (n+1)) (fun a => (q a).succ)
    have h (a : Fin (j+1)) : a=i ∨ ∃ b, i.succAbove b=a := by
      by_cases eq : a=i
      · exact Or.inl eq
      · exact Or.inr (Fin.exists_succAbove_eq eq)
    have inj : Function.Injective f := by
      intro a b eq
      rcases h a with rfl | ⟨a,rfl⟩ <;> rcases h b with rfl | ⟨b,rfl⟩
      · rfl
      · exact (Fin.succ_ne_zero (q b) (by simpa only [f,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] using eq.symm)).elim
      · exact (Fin.succ_ne_zero (q a) (by simpa only [f,Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove] using eq)).elim
      · have he : (q a).succ=(q b).succ := by
          simpa only [f,Fin.insertNth_apply_succAbove] using eq
        exact congrArg i.succAbove (q.injective (Fin.succ_injective _ he))
    exact ⟨⟨f,inj⟩,by simp [f,Fin.insertNth_apply_same]⟩
  refine ⟨forward,back,?_,?_⟩
  · intro q
    apply Subtype.ext
    apply Function.Embedding.ext
    intro a
    by_cases h : a=i
    · subst a
      change Fin.insertNth (α := fun _ => Fin (n+1)) i (0 : Fin (n+1)) (fun k => (forward q k).succ) i = _
      rw [Fin.insertNth_apply_same,q.property]
    · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq h
      change Fin.insertNth (α := fun _ => Fin (n+1)) i (0 : Fin (n+1)) (fun k => (forward q k).succ) (i.succAbove b) = _
      rw [Fin.insertNth_apply_succAbove]
      exact Fin.succ_pred _ (nz q b)
  · intro q
    apply Function.Embedding.ext
    intro b
    change ((Fin.insertNth (α := fun _ => Fin (n+1)) i (0 : Fin (n+1)) (fun k => (q k).succ) (i.succAbove b)).pred (nz (back q) b)) = _
    simp only [Fin.insertNth_apply_succAbove,Fin.pred_succ]




/-- Partition the ordered factorial sum by omission of the first part,
or by the unique coordinate at which it is used. -/
theorem joint_stick_ordered_factorial_split (j n : ℕ)
    (f : (Fin (j+1) ↪ Fin (n+1)) → ℝ) :
    (∑ q, f q) =
      (∑ q : Fin (j+1) ↪ Fin n, f ((jointStickAvoidFirstEquiv (j+1) n).symm q).val)+
      ∑ i : Fin (j+1), ∑ q : Fin j ↪ Fin n,
        f ((jointStickUseFirstEquiv j n i).symm q).val := by
  classical
  let Emb := Fin (j+1) ↪ Fin (n+1)
  let Miss (q : Emb) := ∀ i, q i ≠ 0
  let Q := {q : Emb // ¬Miss q}
  have some (q : Q) : ∃ i, q.val i=0 := by
    by_contra! h
    exact q.property h
  let eq : Q ≃ ((i : Fin (j+1)) × {q : Emb // q i=0}) :=
    { toFun := fun q => ⟨(some q).choose,q.val,(some q).choose_spec⟩
      invFun := fun k => ⟨k.2.val,fun h => h k.1 k.2.property⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro k
        have ki : (some ⟨k.2.val,fun h => h k.1 k.2.property⟩).choose = k.1 :=
          k.2.val.injective ((some ⟨k.2.val,fun h => h k.1 k.2.property⟩).choose_spec.trans k.2.property.symm)
        exact Sigma.subtype_ext ki rfl }
  calc
    _ = (∑ q : {q : Emb // Miss q},f q.val)+(∑ q : Q,f q.val) := by
      exact ((Fintype.sum_equiv (Equiv.sumCompl Miss) _ f (fun _ => rfl)).symm).trans
        (Fintype.sum_sum_type _)
    _ = _ := by
      congr 1
      · exact Fintype.sum_equiv (jointStickAvoidFirstEquiv (j+1) n)
          _ _ (by intro q; simp)
      · calc
          _ = ∑ k : ((i : Fin (j+1)) × {q : Emb // q i=0}), f k.2.val :=
            Fintype.sum_equiv eq _ _ (fun _ => rfl)
          _ = _ := by
            rw [Fintype.sum_sigma]
            apply sum_congr rfl
            intro i _
            exact Fintype.sum_equiv (jointStickUseFirstEquiv j n i) _ _ (by intro q; simp)



/-- Actual pathwise factorial recursion for arbitrary ordered-coordinate
tests, before averaging over the independent first uniform ratio. -/
theorem joint_stick_path_factorial_recursion
    (n j : ℕ) (t : ℝ) (u : ℕ → ℝ) (f : (Fin (j+1) → ℝ) → ℝ) :
    (∑ q : Fin (j+1) ↪ Fin (n+1), f (fun k => jointStickPart t u (q k))) =
      (∑ q : Fin (j+1) ↪ Fin n,
        f (fun k => jointStickPart (t*(1-u 0)) (fun k => u (k+1)) (q k)))+
      ∑ i : Fin (j+1), ∑ q : Fin j ↪ Fin n,
        f (Fin.insertNth (α := fun _ => ℝ) i (t*u 0)
          (fun k => jointStickPart (t*(1-u 0)) (fun k => u (k+1)) (q k))) := by
  classical
  rw [joint_stick_ordered_factorial_split j n
    (fun q => f (fun k => jointStickPart t u (q k)))]
  congr 1
  · apply sum_congr rfl
    intro q _
    apply congrArg f
    funext k
    change jointStickPart t u ((q k).val+1)=_
    exact joint_stick_parts_shift t u _
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro q _
    apply congrArg f
    funext k
    by_cases h : k=i
    · subst k
      change jointStickPart t u ((Fin.insertNth (α := fun _ => Fin (n+1)) i
        (0 : Fin (n+1)) (fun a => (q a).succ) i).val)=_
      simp [Fin.insertNth_apply_same,jointStickPart,jointStickResidual]
    · obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
      change jointStickPart t u ((Fin.insertNth (α := fun _ => Fin (n+1)) i
        (0 : Fin (n+1)) (fun a => (q a).succ) (i.succAbove k)).val)=_
      simp only [Fin.insertNth_apply_succAbove,Fin.val_succ,joint_stick_parts_shift]

end
end Erdos708
