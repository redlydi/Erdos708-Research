import Erdos708.CappedActualAtoms

namespace Erdos708
open Finset
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-capped-prime-power-atoms.md`,
§9, lines 209–211, 215–229. Construct the actual source classes and target
first-small-rare profiles, and assemble the three actual target resources.

The label `none` represents the report's e=1, and `some (p,j)` represents
the actual full atom e=p^j. Selection minimizes the atom value, not its
prime base. Different exponents remain different exact labels. Target
exponents and atom values are unrestricted.

This checkpoint does not supply the bank capacities of line 211, the
source charge bounds of lines 213, 215, 217–227, or the preceding analytic
exclusions. No class-payment inequality is assumed here. In particular
the capped upper strip and the §11 integer endpoint are not concluded.
Both open research problems remain open. All new statements are candidates
pending parent-owned GitHub CI compilation and foundational audit.
-/

def cappedAssemblySmallRareAtoms (M U b : ℕ) (κ T : ℝ) (z : ℕ → ℝ)
    (E : Finset ℕ) : Finset (ℕ × ℕ) :=
  (cappedActualSignificantAtoms M U b κ z).filter (fun u =>
    (u.1 ∈ E ∨ u.2 ≠ 1) ∧ (cappedActualAtomValue u:ℝ) ≤ T)

def cappedAssemblyLargeRareAtoms (M U b : ℕ) (κ T : ℝ) (z : ℕ → ℝ)
    (E : Finset ℕ) : Finset (ℕ × ℕ) :=
  (cappedActualSignificantAtoms M U b κ z).filter (fun u =>
    (u.1 ∈ E ∨ u.2 ≠ 1) ∧ T < (cappedActualAtomValue u:ℝ))

/-- §9: the first actual small rare atom, ordered by its full value. -/
def cappedAssemblyFirstRare (M U b : ℕ) (κ T : ℝ) (z : ℕ → ℝ)
    (E : Finset ℕ) : Option (ℕ × ℕ) := by
  classical
  exact if ne : (cappedAssemblySmallRareAtoms M U b κ T z E).Nonempty then
    some ((exists_min_image (cappedAssemblySmallRareAtoms M U b κ T z E)
      cappedActualAtomValue ne).choose)
  else none

def cappedAssemblyRarePrice (z : ℕ → ℝ) : Option (ℕ × ℕ) → ℝ
  | none => 0
  | some e => cappedActualAtomPrice z e

theorem capped_actual_first_rare_spec (M U b : ℕ) (κ T : ℝ)
    (z : ℕ → ℝ) (E : Finset ℕ) :
    match cappedAssemblyFirstRare M U b κ T z E with
    | none => cappedAssemblySmallRareAtoms M U b κ T z E = ∅
    | some e => e ∈ cappedAssemblySmallRareAtoms M U b κ T z E ∧
        ∀ f ∈ cappedAssemblySmallRareAtoms M U b κ T z E,
          cappedActualAtomValue e ≤ cappedActualAtomValue f := by
  classical
  unfold cappedAssemblyFirstRare
  split_ifs with ne
  · exact (exists_min_image (cappedAssemblySmallRareAtoms M U b κ T z E)
      cappedActualAtomValue ne).choose_spec
  · exact not_nonempty_iff_eq_empty.mp ne

/-- §9 bank verification for a prescribed small rare full atom. Other
specified bases have exact regular exponent one, so they cannot supply
another rare atom. The remaining marker bans force the first rare label. -/
theorem capped_actual_first_rare_bank (M U b : ℕ) (κ T : ℝ)
    (z : ℕ → ℝ) (E Q : Finset ℕ) (e : ℕ × ℕ) (bp : 0 < b)
    (he : e ∈ cappedAssemblySmallRareAtoms M U b κ T z E)
    (regular : ∀ q ∈ Q, q ∉ E ∧ b.factorization q=1)
    (banFirst : ∀ p ∈ E, p ∉ insert e.1 Q →
      p ≤ cappedActualAtomValue e → ¬p ∣ b)
    (banSquare : ∀ p ∈ primesTo M, p ∉ insert e.1 Q →
      p^2 ≤ cappedActualAtomValue e → ¬p^2 ∣ b) :
    cappedAssemblyFirstRare M U b κ T z E=some e := by
  classical
  have spec := capped_actual_first_rare_spec M U b κ T z E
  cases eq : cappedAssemblyFirstRare M U b κ T z E with
  | none =>
      rw [eq] at spec
      have absent := he
      rw [spec] at absent
      exact False.elim (not_mem_empty _ absent)
  | some f =>
      rw [eq] at spec
      obtain ⟨fs,rare,bound⟩ := mem_filter.mp spec.1
      have fa : f ∈ cappedActualAtoms M b :=
        (mem_filter.mp (mem_filter.mp fs).1).1
      have ea : e ∈ cappedActualAtoms M b :=
        (mem_filter.mp (mem_filter.mp (mem_filter.mp he).1).1).1
      have specified : f.1 ∈ insert e.1 Q := by
        by_contra outside
        have high := capped_actual_marker_excludes_rare M b (cappedActualAtomValue e)
          E (insert e.1 Q) bp banFirst banSquare f fa outside rare
        exact (not_lt_of_ge (spec.2 e he)) high
      have sameBase : f.1=e.1 := by
        rcases mem_insert.mp specified with same|fq
        · exact same
        · have reg := regular f.1 fq
          have first : f.2=1 :=
            ((mem_cappedActualAtoms M b f).mp fa).2.2.symm.trans reg.2
          exact False.elim (rare.elim reg.1 (fun ne => ne first))
      apply congrArg some
      apply Prod.ext sameBase
      exact ((mem_cappedActualAtoms M b f).mp fa).2.2.symm.trans
        ((congrArg (fun p => b.factorization p) sameBase).trans
          ((mem_cappedActualAtoms M b e).mp ea).2.2)

/-- §9: the actual first-rare profiles, including absence, are disjoint
and exhaust the chosen target interval profile. A label records the full
exponent, so incompatible powers cannot share a profile. -/
theorem capped_actual_first_rare_partition (I : Finset ℕ) (M U : ℕ)
    (κ T : ℝ) (z : ℕ → ℝ) (E : Finset ℕ) :
    let label := fun b => cappedAssemblyFirstRare M U b κ T z E
    let F := insert none
      ((I.biUnion (fun b => cappedAssemblySmallRareAtoms M U b κ T z E)).image some)
    let B := fun e => I.filter (fun b => label b=e)
    Set.PairwiseDisjoint (↑F : Set (Option (ℕ × ℕ))) B ∧ F.biUnion B=I := by
  classical
  intro label F B
  have maps (b : ℕ) (hb : b ∈ I) : label b ∈ F := by
    cases eq : cappedAssemblyFirstRare M U b κ T z E with
    | none =>
        change cappedAssemblyFirstRare M U b κ T z E ∈ F
        rw [eq]
        exact mem_insert_self _ _
    | some e =>
        have spec := capped_actual_first_rare_spec M U b κ T z E
        rw [eq] at spec
        change cappedAssemblyFirstRare M U b κ T z E ∈ F
        rw [eq]
        exact mem_insert_of_mem (mem_image.mpr
          ⟨e,mem_biUnion.mpr ⟨b,hb,spec.1⟩,rfl⟩)
  constructor
  · intro e he f hf different
    apply disjoint_left.mpr
    intro b hb hc
    exact different ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hc).2)
  · apply Subset.antisymm
    · intro b hb
      obtain ⟨e,he,hb⟩ := mem_biUnion.mp hb
      exact (mem_filter.mp hb).1
    · intro b hb
      exact mem_biUnion.mpr ⟨label b,maps b hb,mem_filter.mpr ⟨hb,rfl⟩⟩

/-- §9 source bookkeeping after the §8 at-most-one-rare exclusion.
On a source row without a large rare atom, its entire significant price
is the actual first-small-rare price plus its regular first-power price. -/
theorem capped_actual_source_small_rare_load (M U a : ℕ) (κ T : ℝ)
    (z : ℕ → ℝ) (E : Finset ℕ)
    (one : ((cappedActualSignificantAtoms M U a κ z).filter
      (fun u => u.1 ∈ E ∨ u.2 ≠ 1)).card ≤ 1)
    (noLarge : cappedAssemblyLargeRareAtoms M U a κ T z E = ∅) :
    (cappedActualSignificantAtoms M U a κ z).sum (cappedActualAtomPrice z) =
      cappedAssemblyRarePrice z (cappedAssemblyFirstRare M U a κ T z E)+
        ((cappedActualSignificantAtoms M U a κ z).filter
          (fun u => u.1 ∉ E ∧ u.2=1)).sum (cappedActualAtomPrice z) := by
  classical
  let S := cappedActualSignificantAtoms M U a κ z
  let R := S.filter (fun u => u.1 ∈ E ∨ u.2 ≠ 1)
  let G := S.filter (fun u => u.1 ∉ E ∧ u.2=1)
  let w := cappedActualAtomPrice z
  have small : R = cappedAssemblySmallRareAtoms M U a κ T z E := by
    ext u
    constructor
    · intro hu
      obtain ⟨us,rare⟩ := mem_filter.mp hu
      have bound : (cappedActualAtomValue u:ℝ) ≤ T := by
        apply le_of_not_gt
        intro large
        have present : u ∈ cappedAssemblyLargeRareAtoms M U a κ T z E :=
          mem_filter.mpr ⟨us,rare,large⟩
        rw [noLarge] at present
        exact not_mem_empty _ present
      exact mem_filter.mpr ⟨us,rare,bound⟩
    · intro hu
      obtain ⟨us,rare,bound⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨us,rare⟩
  have split : S.sum w=R.sum w+G.sum w := by
    simpa only [R,G,not_or,not_not] using
      (sum_filter_add_sum_filter_not S (fun u => u.1 ∈ E ∨ u.2 ≠ 1) w).symm
  have rarePrice : R.sum w =
      cappedAssemblyRarePrice z (cappedAssemblyFirstRare M U a κ T z E) := by
    have spec := capped_actual_first_rare_spec M U a κ T z E
    cases eq : cappedAssemblyFirstRare M U a κ T z E with
    | none =>
        rw [eq] at spec
        rw [small,spec]
        rfl
    | some e =>
        rw [eq] at spec
        have em : e ∈ R := small.symm ▸ spec.1
        have singleton : R={e} := by
          ext u
          constructor
          · intro hu
            exact mem_singleton.mpr (card_le_one.mp one u hu e em)
          · intro hu
            exact (mem_singleton.mp hu).symm ▸ em
        rw [singleton,sum_singleton]
        rfl
  change S.sum w = _+G.sum w
  rw [split,rarePrice]

/-- §9: the actual large-rare, expanded saturated, and expanded
unsaturated source classes form a disjoint partition. The cutoff is
exactly N^(1/3), written as exp(log N/3). This is an accounting identity,
without an assumed transfer estimate for any class. -/
theorem capped_actual_three_source_classes (A : Finset ℕ) (M U h : ℕ)
    (κ : ℝ) (z : ℕ → ℝ) (E : Finset ℕ) :
    let T := Real.exp (Real.log ((M:ℝ)/h)/3)
    let c := cappedActualLoad U z h
    let Y := fun a => c+
      (cappedActualSignificantAtoms M U a κ z).sum (cappedActualAtomPrice z)
    let expanded := fun a => c+
      cappedAssemblyRarePrice z (cappedAssemblyFirstRare M U a κ T z E)
    let L := A.filter (fun a => (cappedAssemblyLargeRareAtoms M U a κ T z E).Nonempty)
    let S := (A\L).filter (fun a => 1 ≤ expanded a)
    let Q := (A\L).filter (fun a => expanded a < 1)
    A=L∪S∪Q ∧ Disjoint L S ∧ Disjoint L Q ∧ Disjoint S Q ∧
      (∑ a ∈ A, max (Y a-2) 0) =
        (∑ a ∈ L, max (Y a-2) 0)+
        (∑ a ∈ S, max (Y a-2) 0)+(∑ a ∈ Q, max (Y a-2) 0) := by
  classical
  intro T c Y expanded L S Q
  have remain : S∪Q=A\L := by
    ext a
    simp only [S,Q,mem_union,mem_filter]
    by_cases sat : 1 ≤ expanded a
    · simp [sat,not_lt.mpr sat]
    · simp [sat,lt_of_not_ge sat]
  have source : L ⊆ A := filter_subset _ _
  have ls : Disjoint L S := disjoint_left.mpr (by
    intro a ha hs
    exact (mem_sdiff.mp (mem_filter.mp hs).1).2 ha)
  have lq : Disjoint L Q := disjoint_left.mpr (by
    intro a ha hq
    exact (mem_sdiff.mp (mem_filter.mp hq).1).2 ha)
  have sq : Disjoint S Q := disjoint_left.mpr (by
    intro a hs hq
    exact (not_lt_of_ge (mem_filter.mp hs).2) (mem_filter.mp hq).2)
  have cover : A=L∪S∪Q := by
    rw [union_assoc,remain,union_comm,sdiff_union_of_subset source]
  have both : Disjoint (L∪S) Q := by
    apply disjoint_left.mpr
    intro a ha hq
    rcases mem_union.mp ha with hl|hs
    · exact disjoint_left.mp lq hl hq
    · exact disjoint_left.mp sq hs hq
  refine ⟨cover,ls,lq,sq,?_⟩
  rw [cover,sum_union both,sum_union ls]

/-- §9: telescope the three resources on the actual exact h-profile.
The sum is bounded by the actual capped target penalty with the original
prime cutoff, including every valuation on the shifted interval. -/
theorem capped_actual_three_target_resources (s M U h : ℕ) (κ : ℝ)
    (z : ℕ → ℝ) (E : Finset ℕ) (um : U ≤ M)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p) :
    let T := Real.exp (Real.log ((M:ℝ)/h)/3)
    let c := cappedActualLoad U z h
    let I := (window s M).filter (fun b => h ∣ b ∧
      ∀ p ∈ primesTo U, ¬p ∣ b/h)
    let S := fun b => cappedActualSignificantAtoms M U b κ z
    let B := fun b => cappedAssemblyLargeRareAtoms M U b κ T z E
    let Y := fun b => c+(S b).sum (cappedActualAtomPrice z)
    let Y₀ := fun b => c+((S b)\(B b)).sum (cappedActualAtomPrice z)
    let expanded := fun b => c+
      cappedAssemblyRarePrice z (cappedAssemblyFirstRare M U b κ T z E)
    (∑ b ∈ I, max (Y b-1) 0) =
      (∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0))+
      (∑ b ∈ I.filter (fun b => 1 ≤ expanded b), max (Y₀ b-1) 0)+
      (∑ b ∈ I.filter (fun b => expanded b < 1), max (Y₀ b-1) 0) ∧
    0 ≤ ∑ b ∈ I, (max (Y b-1) 0-max (Y₀ b-1) 0) ∧
    (∑ b ∈ I, max (Y b-1) 0) ≤
      ∑ b ∈ window s M, max (cappedActualLoad M z b-1) 0 := by
  classical
  intro T c I S B Y Y₀ expanded
  have mono (b : ℕ) (hb : b ∈ I) : Y₀ b ≤ Y b := by
    apply add_le_add_left
    exact sum_le_sum_of_subset_of_nonneg sdiff_subset (fun u hu _ =>
      capped_actual_atom_price_nonneg M b z price u
        (mem_filter.mp (mem_filter.mp hu).1).1)
  have resources := rare_three_resource_identity I Y Y₀ expanded mono
  refine ⟨resources.1,resources.2,?_⟩
  have paid : (∑ b ∈ I, max (Y b-1) 0) ≤
      ∑ b ∈ I, max (cappedActualLoad M z b-1) 0 := by
    apply sum_le_sum
    intro b hb
    obtain ⟨bw,hd,clean⟩ := mem_filter.mp hb
    have bp : 0 < b := by have := (mem_Ioc.mp bw).1; omega
    have core := capped_actual_profile_small_load M U b h z um bp hd clean
    have load := (capped_actual_significant_load_le M U b κ z price).2
    rw [core] at load
    exact load
  exact paid.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun b _ _ => le_max_right _ _))

end
end Erdos708
