import Erdos708.PrefixTransfer

namespace Erdos708
open Finset

noncomputable section

def stoppingPrefixMask (P : Finset ℕ) : Option ℕ → Finset ℕ
  | none => ∅
  | some v => P.filter (· ≤ v)

def IsStoppingPrefix (P : Finset ℕ) (w : ℕ → ℝ) (s t : ℝ) : Option ℕ → Prop
  | none => t < s
  | some v => v ∈ P ∧ t < s+(P.filter (· ≤ v)).sum w ∧
      s+(P.filter (· < v)).sum w ≤ t

local instance (P : Finset ℕ) (w : ℕ → ℝ) (s t : ℝ) (v : Option ℕ) :
    Decidable (IsStoppingPrefix P w s t v) := Classical.propDecidable _

theorem stopping_prefix_unique (P : Finset ℕ) (w : ℕ → ℝ) (s t : ℝ)
    (wp : ∀ i ∈ P, 0 ≤ w i) (v u : Option ℕ)
    (hv : IsStoppingPrefix P w s t v) (hu : IsStoppingPrefix P w s t u) : v = u := by
  cases v with
  | none =>
    cases u with
    | none => rfl
    | some u =>
      change t < s at hv
      change u ∈ P ∧ t < s+(P.filter (· ≤ u)).sum w ∧
        s+(P.filter (· < u)).sum w ≤ t at hu
      have nn : 0 ≤ (P.filter (· < u)).sum w :=
        sum_nonneg fun i hi => wp i (mem_filter.mp hi).1
      exfalso
      linarith [hu.2.2]
  | some v =>
    cases u with
    | none =>
      change t < s at hu
      change v ∈ P ∧ t < s+(P.filter (· ≤ v)).sum w ∧
        s+(P.filter (· < v)).sum w ≤ t at hv
      have nn : 0 ≤ (P.filter (· < v)).sum w :=
        sum_nonneg fun i hi => wp i (mem_filter.mp hi).1
      exfalso
      linarith [hv.2.2]
    | some u =>
      change v ∈ P ∧ t < s+(P.filter (· ≤ v)).sum w ∧
        s+(P.filter (· < v)).sum w ≤ t at hv
      change u ∈ P ∧ t < s+(P.filter (· ≤ u)).sum w ∧
        s+(P.filter (· < u)).sum w ≤ t at hu
      congr 1
      rcases lt_trichotomy v u with lt|eq|gt
      · have sub : P.filter (· ≤ v) ⊆ P.filter (· < u) := by
          intro i hi
          exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_lt lt⟩
        have l := sum_le_sum_of_subset_of_nonneg (f := w) sub
          (fun i hi _ => wp i (mem_filter.mp hi).1)
        linarith [hv.2.1,hu.2.2]
      · exact eq
      · have sub : P.filter (· ≤ u) ⊆ P.filter (· < v) := by
          intro i hi
          exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_lt gt⟩
        have l := sum_le_sum_of_subset_of_nonneg (f := w) sub
          (fun i hi _ => wp i (mem_filter.mp hi).1)
        linarith [hu.2.1,hv.2.2]

theorem stopping_prefix_exists (P : Finset ℕ) (w : ℕ → ℝ) (s t : ℝ)
    (wp : ∀ i ∈ P, 0 ≤ w i) (cross : t < s+P.sum w) :
    ∃ v : Option ℕ, IsStoppingPrefix P w s t v := by
  classical
  by_cases h : t < s
  · exact ⟨none,h⟩
  let F := P.filter (fun v => t < s+(P.filter (· ≤ v)).sum w)
  have ne : F.Nonempty := by
    have p : P.Nonempty := by
      by_contra pn
      rw [Finset.not_nonempty_iff_eq_empty.mp pn] at cross
      simp at cross
      linarith
    have eq : P.filter (· ≤ P.max' p) = P :=
      filter_true_of_mem fun i hi => Finset.le_max' P i hi
    exact ⟨P.max' p,mem_filter.mpr ⟨max'_mem P p,by rwa [eq]⟩⟩
  let v := F.min' ne
  have vm := mem_filter.mp (min'_mem F ne)
  refine ⟨some v,vm.1,vm.2,?_⟩
  by_contra! bad
  let Q := P.filter (· < v)
  have q : Q.Nonempty := by
    by_contra qn
    have e : Q = ∅ := Finset.not_nonempty_iff_eq_empty.mp qn
    change t < s+Q.sum w at bad
    rw [e,sum_empty,add_zero] at bad
    exact h bad
  let u := Q.max' q
  have um := mem_filter.mp (max'_mem Q q)
  have eq : P.filter (· ≤ u) = Q := by
    ext i
    simp only [Q,mem_filter]
    constructor
    · exact fun hi => ⟨hi.1,hi.2.trans_lt um.2⟩
    · exact fun hi => ⟨hi.1,Finset.le_max' Q i (mem_filter.mpr hi)⟩
  have uf : u ∈ F := mem_filter.mpr ⟨um.1,by rwa [eq]⟩
  exact not_lt_of_ge (Finset.min'_le F u uf) um.2

theorem stopping_prefix_bank_disjoint (I : Finset ℕ) (P : ℕ → Finset ℕ)
    (w : ℕ → ℝ) (s t : ℝ) (wp : ∀ i, 0 ≤ w i) :
    (Set.univ : Set (Option ℕ)).PairwiseDisjoint
      (fun v => I.filter (fun b => IsStoppingPrefix (P b) w s t v)) := by
  classical
  intro v hv u hu ne
  apply disjoint_left.mpr
  intro b vb ub
  exact ne (stopping_prefix_unique (P b) w s t (fun i _ => wp i) v u
    (mem_filter.mp vb).2 (mem_filter.mp ub).2)

theorem stopping_prefix_inside_retained (P : Finset ℕ) (w : ℕ → ℝ)
    (s t X : ℝ) (v : Option ℕ) (wp : ∀ i ∈ P, 0 ≤ w i)
    (load : X = s+P.sum w) (early : t < X-1)
    (retained : s+(stoppingPrefixMask P v).sum w ≥ X-1) :
    ∃ u : Option ℕ, IsStoppingPrefix P w s t u ∧
      stoppingPrefixMask P u ⊆ stoppingPrefixMask P v := by
  have cr : t < s+P.sum w := by linarith
  obtain ⟨u,hu⟩ := stopping_prefix_exists P w s t wp cr
  refine ⟨u,hu,?_⟩
  cases u with
  | none => simp [stoppingPrefixMask]
  | some u =>
    change u ∈ P ∧ t < s+(P.filter (· ≤ u)).sum w ∧
      s+(P.filter (· < u)).sum w ≤ t at hu
    cases v with
    | none =>
      simp only [stoppingPrefixMask,sum_empty,add_zero] at retained
      have nn : 0 ≤ (P.filter (· < u)).sum w :=
        sum_nonneg fun i hi => wp i (mem_filter.mp hi).1
      exfalso
      linarith [hu.2.2]
    | some v =>
      simp only [stoppingPrefixMask] at retained ⊢
      have le : u ≤ v := by
        by_contra! lt
        have sub : P.filter (· ≤ v) ⊆ P.filter (· < u) := by
          intro i hi
          exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans_lt lt⟩
        have l := sum_le_sum_of_subset_of_nonneg (f := w) sub
          (fun i hi _ => wp i (mem_filter.mp hi).1)
        linarith [hu.2.2]
      intro i hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans le⟩

end

end Erdos708
