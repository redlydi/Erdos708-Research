import Erdos708.JointActualFactorial

namespace Erdos708
open Finset Filter Real MeasureTheory Topology
noncomputable section

private theorem joint_canonical_tuple_delta (c : ℝ) (P : Finset ℕ)
    (x : ℕ → JointActualRectangle c) (j : ℕ) (d : ℝ) (q : Fin j → P)
    (inj : Function.Injective q) :
    jointActualDeltaPrice c j d (fun i => x (q i).val) =
      maskDelta (fun B => max (B.sum (fun p => ((x p).2:ℝ))-d-1) 0)
        (univ.image (fun i => (q i).val)) := by
  let w (p : ℕ) : ℝ := ((x p).2:ℝ)
  classical
  let r : Fin j → ℕ := fun i => (q i).val
  have ri : Function.Injective r := Subtype.val_injective.comp inj
  have card : (univ.image r).card = j := by
    rw [card_image_of_injective _ ri]
    simp
  change (∑ E ∈ (univ : Finset (Fin j)).powerset,
    (-1:ℝ)^(j-E.card)*max ((∑ i ∈ E, w (r i))-d-1) 0) = _
  unfold maskDelta
  apply sum_bij (fun E _ => E.image r)
  · intro E hE
    exact mem_powerset.mpr (image_subset_image (mem_powerset.mp hE))
  · intro E _ F _ h
    exact (Finset.image_injective ri) h
  · intro B hB
    let E := univ.filter (fun i => r i ∈ B)
    have image : E.image r = B := by
      ext p
      constructor
      · intro hp
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
        exact (mem_filter.mp hi).2
      · intro hp
        obtain ⟨i,hi,eq⟩ := mem_image.mp ((mem_powerset.mp hB) hp)
        exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,by change (q i).val ∈ B; exact eq.symm ▸ hp⟩,eq⟩
    exact ⟨E,mem_powerset.mpr (filter_subset _ _),image⟩
  · intro E _
    rw [card,card_image_of_injective _ ri]
    change _ = (-1:ℝ)^(j-E.card)*max ((∑ p ∈ E.image r, w p)-d-1) 0
    rw [sum_image ri.injOn]


private theorem joint_canonical_ordered_mask_sum (P : Finset ℕ) (j : ℕ)
    (a : Finset ℕ → ℝ) :
    (∑ q : Fin j → P,
      if Function.Injective q then a (univ.image (fun i => (q i).val)) else 0) =
      (j.factorial:ℝ)*(∑ D ∈ P.powersetCard j, a D) := by
  classical
  let Q := (univ : Finset (Fin j → P)).filter Function.Injective
  let im (q : Fin j → P) := univ.image (fun i => (q i).val)
  have maps (q : Fin j → P) (hq : q ∈ Q) : im q ∈ P.powersetCard j := by
    have qi := (mem_filter.mp hq).2
    apply mem_powersetCard.mpr
    constructor
    · intro p hp
      obtain ⟨i,_,rfl⟩ := mem_image.mp hp
      exact (q i).property
    · dsimp [im]
      have qi' : Function.Injective (fun i : Fin j => (q i).val) := fun _ _ h => qi (Subtype.ext h)
      rw [card_image_of_injective _ qi']
      simp
  have fiber (D : Finset ℕ) (hd : D ∈ P.powersetCard j) :
      (Q.filter (fun q => im q = D)).card = j.factorial := by
    obtain ⟨ds,dc⟩ := mem_powersetCard.mp hd
    let T := Q.filter (fun q => im q = D)
    have qi (q : T) : Function.Injective q.val :=
      (mem_filter.mp (mem_filter.mp q.property).1).2
    have qe (q : T) : im q.val = D := (mem_filter.mp q.property).2
    let forward (q : T) : Fin j ≃ D := Equiv.ofBijective
      (fun i => ⟨(q.val i).val, by
        rw [← qe q]
        exact mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩)
      ⟨by
        intro i k h
        exact qi q (Subtype.ext (congrArg (fun p : D => p.val) h)), by
        intro p
        have hp : p.val ∈ im q.val := (qe q).symm ▸ p.property
        obtain ⟨i,_,hi⟩ := mem_image.mp hp
        exact ⟨i,Subtype.ext hi⟩⟩
    let r (e : Fin j ≃ D) : Fin j → P := fun i => ⟨(e i).val,ds (e i).property⟩
    have ri (e : Fin j ≃ D) : Function.Injective (r e) := by
      intro i k h
      exact e.injective (Subtype.ext (congrArg (fun p : P => p.val) h))
    have re (e : Fin j ≃ D) : im (r e) = D := by
      ext p
      constructor
      · intro hp
        obtain ⟨i,_,rfl⟩ := mem_image.mp hp
        exact (e i).property
      · intro hp
        obtain ⟨i,hi⟩ := e.surjective ⟨p,hp⟩
        exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
    let equiv : T ≃ (Fin j ≃ D) :=
      { toFun := forward
        invFun := fun e => ⟨r e,mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,ri e⟩,re e⟩⟩
        left_inv := by
          intro q
          apply Subtype.ext
          funext i
          apply Subtype.ext
          rfl
        right_inv := by
          intro e
          ext i
          rfl }
    have eqcard : Fintype.card (Fin j) = Fintype.card D := by simp [dc]
    have count := (Fintype.card_congr equiv).trans
      (Fintype.card_equiv (Fintype.equivOfCardEq eqcard))
    simpa only [Fintype.card_coe,Fintype.card_fin,T] using count
  have restrict : (∑ q : Fin j → P,
      if Function.Injective q then a (im q) else 0) = ∑ q ∈ Q, a (im q) := by
    simp only [Q,sum_filter]
  rw [restrict,← sum_fiberwise_of_maps_to maps]
  calc
    _ = ∑ D ∈ P.powersetCard j, (j.factorial:ℝ)*a D := by
      apply sum_congr rfl
      intro D hd
      calc
        _ = ∑ _q ∈ Q.filter (fun q => im q = D), a D := by
          apply sum_congr rfl
          intro q hq
          rw [(mem_filter.mp hq).2]
        _ = _ := by rw [sum_const,nsmul_eq_mul,fiber D hd]
    _ = _ := (mul_sum _ _ _).symm


/-- Canonical rank expansion: the original lower hinge of one finite
marked configuration is exactly its finite sum of normalized factorial
tests. No stochastic or arithmetic assumptions enter this identity. -/
theorem joint_canonical_factorial_interpolation (c : ℝ) (P : Finset ℕ)
    (x : ℕ → JointActualRectangle c) (d : ℝ) (K : ℕ) (bound : P.card≤K) :
    (∑ j ∈ range (K+1),
      (∑ q : Fin j → P, if Function.Injective q then
        jointActualDeltaPrice c j d (fun i => x (q i).val) else 0)/(j.factorial:ℝ)) =
      max (P.sum (fun p => ((x p).2:ℝ))-d-1) 0 := by
  classical
  let f (B : Finset ℕ) := max (B.sum (fun p => ((x p).2:ℝ))-d-1) 0
  have compt (j : ℕ) :
      (∑ q : Fin j → P, if Function.Injective q then
        jointActualDeltaPrice c j d (fun i => x (q i).val) else 0)/(j.factorial:ℝ) =
      ∑ D ∈ P.powersetCard j, maskDelta f D := by
    have eq : (∑ q : Fin j → P, if Function.Injective q then
        jointActualDeltaPrice c j d (fun i => x (q i).val) else 0) =
        ∑ q : Fin j → P, if Function.Injective q then maskDelta f (univ.image (fun i => (q i).val)) else 0 := by
      apply sum_congr rfl
      intro q _
      split_ifs with h
      · exact joint_canonical_tuple_delta c P x j d q h
      · rfl
    rw [eq,joint_canonical_ordered_mask_sum,mul_div_cancel_left₀ _ (by positivity)]
  simp_rw [compt]
  have maps : ∀ D ∈ P.powerset, D.card ∈ range (K+1) :=
    fun D hD => mem_range.mpr (Nat.lt_succ_of_le ((card_le_card (mem_powerset.mp hD)).trans bound))
  have fiber (j : ℕ) : P.powerset.filter (fun D => D.card=j)=P.powersetCard j := by
    ext D; simp only [mem_filter,mem_powerset,mem_powersetCard]
  have partition := sum_fiberwise_of_maps_to (s := P.powerset) (t := range (K+1))
    (g := Finset.card) maps (maskDelta f)
  simpa only [fiber,mask_interpolation,f] using partition

/-- Identify the expected canonical hinge once the marked configuration
has the exact factorial laws. This reduces that identification to the
separate stick-breaking factorial moment theorem. -/
theorem joint_canonical_hinge_from_factorial
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (c d : ℝ)
    (ν : FiniteMeasure (JointActualRectangle c)) (P : Ω → Finset ℕ)
    (x : Ω → ℕ → JointActualRectangle c)
    (K : ℕ) (rank : ∀ᵐ a ∂μ, (P a).card ≤ K)
    (moments : ∀ j ≤ K,
      let F := fun a => ∑ q : Fin j → P a, if Function.Injective q then
        jointActualDeltaPrice c j d (fun i => x a (q i).val) else 0
      Integrable F μ ∧ (∫ a, F a ∂μ) =
        ∫ z, jointActualDeltaPrice c j d z ∂(jointActualFactorialLimit c j ν).toMeasure) :
    (∫ a, max ((P a).sum (fun p => ((x a p).2:ℝ))-d-1) 0 ∂μ) =
      ∑ j ∈ range (K+1),
        (∫ z, jointActualDeltaPrice c j d z ∂(jointActualFactorialLimit c j ν).toMeasure)/(j.factorial:ℝ) := by
  classical
  let F (j : ℕ) (a : Ω) : ℝ := ∑ q : Fin j → P a, if Function.Injective q then
    jointActualDeltaPrice c j d (fun i => x a (q i).val) else 0
  have eq : (fun a => max ((P a).sum (fun p => ((x a p).2:ℝ))-d-1) 0) =ᵐ[μ]
      fun a => ∑ j ∈ range (K+1), F j a/(j.factorial:ℝ) := by
    filter_upwards [rank] with a ha using (joint_canonical_factorial_interpolation c (P a) (x a) d K ha).symm
  rw [integral_congr_ae eq,integral_finset_sum]
  · apply sum_congr rfl
    intro j hj
    rw [integral_div,(moments j (Nat.le_of_lt_succ (mem_range.mp hj))).2]
  · intro j hj
    exact (moments j (Nat.le_of_lt_succ (mem_range.mp hj))).1.div_const _

end
end Erdos708
