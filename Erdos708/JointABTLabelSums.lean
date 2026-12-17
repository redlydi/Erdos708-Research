import Erdos708.JointABTLabelDeletion

namespace Erdos708
open Set Finset
open scoped ENNReal
noncomputable section

def abtChartErase {X : Type*} : (z : ABTChart X) → Fin z.1 → ABTChart X
  | ⟨0,_⟩, i => Fin.elim0 i
  | ⟨n+1,z⟩, i => ⟨n,fun j => z (i.succAbove j)⟩

abbrev ABTSlot {ι X : Type*} (q : ι → ABTChart X) := Σ k : ι, Fin (q k).1

def abtSlotDelete {ι X : Type*} [DecidableEq ι] (q : ι → ABTChart X) (p : ABTSlot q) :
    ι → ABTChart X := Function.update q p.1 (abtChartErase (q p.1) p.2)

def abtSlotPoint {ι X : Type*} (q : ι → ABTChart X) (p : ABTSlot q) : X := (q p.1).2 p.2

theorem abt_chart_delete_sum_fin {ι X : Type*} [DecidableEq ι]
    (q : ι → ABTChart X) (k : ι) (F : X × (ι → ABTChart X) → ℝ≥0∞)
    (z : ABTChart X) :
    abtChartDeleteSum (fun p => F (p.1,Function.update q k p.2)) z =
      ∑ i : Fin z.1, F (z.2 i,Function.update q k (abtChartErase z i)) := by
  rcases z with ⟨n,z⟩
  cases n with
  | zero => simp [abtChartDeleteSum]
  | succ n => rfl

theorem abt_global_delete_sum_slots {ι X : Type*} [DecidableEq ι]
    (q : ι → ABTChart X) (F : X × (ι → ABTChart X) → ℝ≥0∞) :
    (∑' k : ι, abtGlobalDeleteSum k F q) =
      ∑' p : ABTSlot q, F (abtSlotPoint q p,abtSlotDelete q p) := by
  rw [ENNReal.tsum_sigma']
  congr 1
  funext k
  rw [tsum_fintype]
  exact abt_chart_delete_sum_fin q k F (q k)

def ABTTrace {ι : Type u} {X : Type v} [DecidableEq ι] : ℕ → (ι → ABTChart X) → Type u :=
  fun n q => match n with
  | 0 => PUnit.{u+1}
  | n+1 => Σ a : ABTSlot q, ABTTrace n (abtSlotDelete q a)

def abtTracePoints {ι X : Type*} [DecidableEq ι] :
    (n : ℕ) → (q : ι → ABTChart X) → ABTTrace n q → Fin n → X
  | 0,_,_ => Fin.elim0
  | n+1,q,a => Fin.cons (abtSlotPoint q a.1) (abtTracePoints n (abtSlotDelete q a.1) a.2)

def abtTraceResidual {ι X : Type*} [DecidableEq ι] :
    (n : ℕ) → (q : ι → ABTChart X) → ABTTrace n q → (ι → ABTChart X)
  | 0,q,_ => q
  | n+1,q,a => abtTraceResidual n (abtSlotDelete q a.1) a.2

theorem abt_ordered_delete_trace_sum {ι X : Type*} [DecidableEq ι]
    (n : ℕ) (q : ι → ABTChart X) (F : (Fin n → X) × (ι → ABTChart X) → ℝ≥0∞) :
    abtOrderedDelete n F q =
      ∑' a : ABTTrace n q, F (abtTracePoints n q a,abtTraceResidual n q a) := by
  induction n generalizing q with
  | zero => simp [ABTTrace,abtOrderedDelete,abtTracePoints,abtTraceResidual,tsum_fintype]
  | succ n ih =>
    change (∑' k : ι, abtGlobalDeleteSum k
      (fun p => abtOrderedDelete n (fun u => F (Fin.cons p.1 u.1,u.2)) p.2) q) = _
    rw [abt_global_delete_sum_slots]
    change _ = ∑' a : Σ p : ABTSlot q, ABTTrace n (abtSlotDelete q p), _
    conv_rhs => rw [ENNReal.tsum_sigma']
    congr 1
    funext a
    exact ih _ _


def abtSlotsToActive {ι X : Type*} (q : ι → ABTChart X) : ABTSlot q ≃ ABTActiveLabel q where
  toFun p := ⟨(p.1,p.2.val),p.2.isLt⟩
  invFun p := ⟨p.val.1,⟨p.val.2,p.property⟩⟩
  left_inv := by rintro ⟨k,i⟩; rfl
  right_inv := by rintro ⟨⟨k,v⟩,h⟩; rfl

theorem abtSlotDeleteOwnership {ι X : Type*} [DecidableEq ι] (q : ι → ABTChart X)
    (a : ABTSlot q) :
    ∃ e : ABTSlot (abtSlotDelete q a) ≃ {b : ABTSlot q // b ≠ a},
      ∀ p, abtSlotPoint q (e p).val = abtSlotPoint (abtSlotDelete q a) p := by
  classical
  rcases a with ⟨k,i⟩
  have H (z : ABTChart X) (i : Fin z.1) :
      ∃ e : ABTSlot (Function.update q k (abtChartErase z i)) ≃
        {b : ABTSlot (Function.update q k z) // (abtSlotsToActive _ b).val ≠ (k,i.val)},
        ∀ p, abtSlotPoint (Function.update q k z) (e p).val =
          abtSlotPoint (Function.update q k (abtChartErase z i)) p := by
    rcases z with ⟨n,z⟩
    cases n with
    | zero => exact Fin.elim0 i
    | succ n =>
      let I := abtDeleteLabelEmbedding q k n z i
      let F (p : ABTSlot (abtUpdDelete q k n z i)) :
          {b : ABTSlot (abtUpdFull q k n z) // (abtSlotsToActive _ b).val ≠ (k,i.val)} :=
        ⟨(abtSlotsToActive _).symm (I (abtSlotsToActive _ p)),by
          rw [Equiv.apply_symm_apply]
          exact (abt_delete_label_range q k n z i _).mp ⟨_,rfl⟩⟩
      have inj : Function.Injective F := by
        intro a b h
        have h' := congrArg Subtype.val h
        exact (abtSlotsToActive _).injective ((abt_delete_label_injective q k n z i)
          ((abtSlotsToActive _).symm.injective h'))
      have surj : Function.Surjective F := by
        intro p
        obtain ⟨a,ha⟩ := (abt_delete_label_range q k n z i _).mpr p.property
        refine ⟨(abtSlotsToActive _).symm a,Subtype.ext ?_⟩
        dsimp only [F]
        rw [Equiv.apply_symm_apply]
        dsimp only [I]
        rw [ha,Equiv.symm_apply_apply]
      refine ⟨Equiv.ofBijective F ⟨inj,surj⟩,?_⟩
      intro p
      have h := abt_delete_label_point q k n z i (abtSlotsToActive _ p)
      change abtActivePoint (I (abtSlotsToActive _ p)) =
        abtActivePoint (abtSlotsToActive _ p) at h
      change abtActivePoint (abtSlotsToActive _ ((F p).val)) =
        abtActivePoint (abtSlotsToActive _ p)
      dsimp only [F]
      rw [Equiv.apply_symm_apply]
      exact h
  have h := H (q k) i
  have up : Function.update q k (q k) = q := by
    funext l
    by_cases h : l=k
    · subst l; simp
    · rw [Function.update_of_ne h]
  rw [up] at h
  obtain ⟨e,he⟩ := h
  have eq (b : ABTSlot q) : (abtSlotsToActive q b).val ≠ (k,i.val) ↔ b ≠ ⟨k,i⟩ := by
    constructor
    · intro h eq
      exact h (congrArg (fun p => (abtSlotsToActive q p).val) eq)
    · intro h eq
      exact h ((abtSlotsToActive q).injective (Subtype.ext eq))
  let f := e.trans (Equiv.subtypeEquivRight eq)
  exact ⟨f,he⟩


abbrev ABTOrderedSlots (n : ℕ) (α : Type*) :=
  {u : Fin n → α // Function.Injective u}

def abtOrderedSlotsCongr {α β : Type*} (e : α ≃ β) (n : ℕ) :
    ABTOrderedSlots n α ≃ ABTOrderedSlots n β where
  toFun a := ⟨e ∘ a.val,e.injective.comp a.property⟩
  invFun b := ⟨e.symm ∘ b.val,e.symm.injective.comp b.property⟩
  left_inv a := Subtype.ext (funext fun i => e.symm_apply_apply _)
  right_inv a := Subtype.ext (funext fun i => e.apply_symm_apply _)

def abtOrderedSlotsCons {α : Type*} (n : ℕ) :
    (Σ a : α, ABTOrderedSlots n {b : α // b ≠ a}) ≃ ABTOrderedSlots (n+1) α where
  toFun p := ⟨Fin.cons p.1 (fun i => (p.2.val i).val),by
    intro i j h
    revert h
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun j h => ?_) j
      exact False.elim ((p.2.val j).property h.symm)
    · refine Fin.cases (fun h => ?_) (fun j h => ?_) j
      · exact False.elim ((p.2.val i).property h)
      · exact congrArg Fin.succ (p.2.property (Subtype.ext h))⟩
  invFun p := ⟨p.val 0,⟨fun i => ⟨p.val i.succ,fun h => Fin.succ_ne_zero i (p.property h)⟩,
    fun i j h => Fin.succ_injective _ (p.property (congrArg Subtype.val h))⟩⟩
  left_inv p := by
    rcases p with ⟨a,p⟩
    rfl
  right_inv p := Subtype.ext (funext fun i => Fin.cases rfl (fun _ => rfl) i)

def abtSlotRemaining {ι X : Type*} [DecidableEq ι] (q : ι → ABTChart X)
    (a : ABTSlot q) : ABTSlot (abtSlotDelete q a) ≃ {b : ABTSlot q // b ≠ a} :=
  Classical.choose (abtSlotDeleteOwnership q a)

theorem abtSlotRemaining_point {ι X : Type*} [DecidableEq ι] (q : ι → ABTChart X)
    (a : ABTSlot q) (b : ABTSlot (abtSlotDelete q a)) :
    abtSlotPoint q (abtSlotRemaining q a b).val = abtSlotPoint (abtSlotDelete q a) b :=
  Classical.choose_spec (abtSlotDeleteOwnership q a) b

def abtTraceOriginal {ι X : Type*} [DecidableEq ι] :
    (n : ℕ) → (q : ι → ABTChart X) → ABTTrace n q ≃ ABTOrderedSlots n (ABTSlot q)
  | 0,q => {
      toFun := fun _ => ⟨Fin.elim0,fun i => Fin.elim0 i⟩
      invFun := fun _ => PUnit.unit
      left_inv := fun a => by cases a; rfl
      right_inv := fun a => Subtype.ext (funext fun i => Fin.elim0 i) }
  | n+1,q => (Equiv.sigmaCongrRight (fun a =>
        (abtTraceOriginal n (abtSlotDelete q a)).trans
          (abtOrderedSlotsCongr (abtSlotRemaining q a) n))).trans (abtOrderedSlotsCons n)

theorem abt_trace_original_points {ι X : Type*} [DecidableEq ι]
    (n : ℕ) (q : ι → ABTChart X) (a : ABTTrace n q) (i : Fin n) :
    abtTracePoints n q a i = abtSlotPoint q ((abtTraceOriginal n q a).val i) := by
  induction n generalizing q with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rcases a with ⟨a,b⟩
    refine Fin.cases ?_ (fun i => ?_) i
    · rfl
    · change abtTracePoints n (abtSlotDelete q a) b i =
        abtSlotPoint q (abtSlotRemaining q a ((abtTraceOriginal n (abtSlotDelete q a) b).val i)).val
      rw [abtSlotRemaining_point]
      exact ih _ _ _


theorem abt_trace_residual_ownership {ι X : Type*} [DecidableEq ι]
    (n : ℕ) (q : ι → ABTChart X) (a : ABTTrace n q) :
    ∃ e : ABTSlot (abtTraceResidual n q a) → ABTSlot q,
      Function.Injective e ∧
      (∀ p, abtSlotPoint q (e p) = abtSlotPoint (abtTraceResidual n q a) p) ∧
      Set.range e = (Set.range (abtTraceOriginal n q a).val)ᶜ := by
  induction n generalizing q with
  | zero =>
    refine ⟨id,Function.injective_id,fun _ => rfl,?_⟩
    ext x
    simp [abtTraceOriginal]
  | succ n ih =>
    rcases a with ⟨a,b⟩
    let q' := abtSlotDelete q a
    obtain ⟨e,ei,ep,er⟩ := ih q' b
    let h := abtSlotRemaining q a
    let l (p : ABTSlot (abtTraceResidual n q' b)) := (h (e p)).val
    refine ⟨l,fun x y eq => ei (h.injective (Subtype.ext eq)),fun p =>
      (abtSlotRemaining_point q a (e p)).trans (ep p),?_⟩
    have head : (abtTraceOriginal (n+1) q ⟨a,b⟩).val 0 = a := rfl
    have tail (j : Fin n) : (abtTraceOriginal (n+1) q ⟨a,b⟩).val j.succ =
        (h ((abtTraceOriginal n q' b).val j)).val := rfl
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      rintro ⟨i,hi⟩
      revert hi
      refine Fin.cases ?_ (fun j => ?_) i
      · intro he
        rw [head] at he
        exact (h (e y)).property he.symm
      · intro he
        rw [tail] at he
        have eq := h.injective (Subtype.ext he)
        have bad : e y ∈ (Set.range (abtTraceOriginal n q' b).val)ᶜ := by
          rw [←er]; exact ⟨_,rfl⟩
        exact bad ⟨j,eq⟩
    · intro hx
      have ha : x≠a := fun eq => hx ⟨0,head.trans eq.symm⟩
      let y := h.symm ⟨x,ha⟩
      have hy : y ∈ (Set.range (abtTraceOriginal n q' b).val)ᶜ := by
        rintro ⟨j,eq⟩
        apply hx
        refine ⟨j.succ,?_⟩
        rw [tail,eq]
        exact congrArg Subtype.val (h.apply_symm_apply ⟨x,ha⟩)
      rw [←er] at hy
      obtain ⟨w,hw⟩ := hy
      exact ⟨w,(congrArg (fun u => (h u).val) hw).trans
        (congrArg Subtype.val (h.apply_symm_apply ⟨x,ha⟩))⟩

def abtOrderedResidual {ι X : Type*} [DecidableEq ι] (n : ℕ) (q : ι → ABTChart X)
    (u : ABTOrderedSlots n (ABTSlot q)) : ι → ABTChart X :=
  abtTraceResidual n q ((abtTraceOriginal n q).symm u)

theorem abt_ordered_delete_original_sum {ι X : Type*} [DecidableEq ι]
    (n : ℕ) (q : ι → ABTChart X) (F : (Fin n → X) × (ι → ABTChart X) → ℝ≥0∞) :
    abtOrderedDelete n F q =
      ∑' u : ABTOrderedSlots n (ABTSlot q), F (abtSlotPoint q ∘ u.val,abtOrderedResidual n q u) := by
  rw [abt_ordered_delete_trace_sum]
  have h := (abtTraceOriginal n q).tsum_eq
    (fun u => F (abtSlotPoint q ∘ u.val,abtOrderedResidual n q u))
  rw [← h]
  congr 1
  funext a
  congr 2
  · exact funext (abt_trace_original_points n q a)
  · unfold abtOrderedResidual
    rw [Equiv.symm_apply_apply]

theorem abt_ordered_residual_no_void {ι X : Type*} [DecidableEq ι]
    (n : ℕ) (q : ι → ABTChart X) (u : ABTOrderedSlots n (ABTSlot q)) (W : Set X) :
    (∀ p : ABTSlot (abtOrderedResidual n q u), abtSlotPoint _ p ∉ W) ↔
      ∀ p : ABTSlot q, p ∉ Set.range u.val → abtSlotPoint q p ∉ W := by
  obtain ⟨e,_,ep,er⟩ := abt_trace_residual_ownership n q ((abtTraceOriginal n q).symm u)
  have er' : Set.range e = (Set.range u.val)ᶜ := by simpa only [Equiv.apply_symm_apply] using er
  constructor
  · intro h p hp
    have hx : p ∈ Set.range e := by rw [er']; exact hp
    obtain ⟨a,rfl⟩ := hx
    rw [ep]
    exact h a
  · intro h a
    have hx : e a ∈ (Set.range u.val)ᶜ := by rw [←er']; exact ⟨a,rfl⟩
    simpa only [ep] using h (e a) hx

end
end Erdos708
