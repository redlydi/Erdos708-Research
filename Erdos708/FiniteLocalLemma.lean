import Erdos708.GroupCompositeRepair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace Erdos708
open Finset

noncomputable def avoidEvents {E Ω : Type*} (X : Finset Ω)
    (bad : E → Ω → Prop) (T : Finset E) : Finset Ω := by
  classical
  exact X.filter (fun w => ∀ j∈T, ¬bad j w)

noncomputable def badAmong {E Ω : Type*} (X : Finset Ω)
    (bad : E → Ω → Prop) (T : Finset E) (i : E) : Finset Ω := by
  classical
  exact (avoidEvents X bad T).filter (bad i)

private theorem avoid_mono {E Ω : Type*} (X : Finset Ω)
    (bad : E → Ω → Prop) {U T : Finset E} (h : U⊆T) :
    avoidEvents X bad T ⊆ avoidEvents X bad U := by
  classical
  intro w hw
  obtain ⟨wx,ha⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨wx,fun j hj=>ha j (h hj)⟩

private theorem avoidance_union_bound {E Ω : Type*} [DecidableEq E] [DecidableEq Ω]
    (X : Finset Ω) (bad : E → Ω → Prop) (T U V : Finset E)
    (cover : T⊆U∪V) :
    (avoidEvents X bad U).card ≤ (avoidEvents X bad T).card +
      ∑ j∈V,(badAmong X bad U j).card := by
  classical
  have sub : avoidEvents X bad U ⊆
      avoidEvents X bad T ∪ V.biUnion (badAmong X bad U) := by
    intro w hw
    by_cases h : w∈avoidEvents X bad T
    · exact mem_union_left _ h
    · apply mem_union_right
      have xw := (mem_filter.mp hw).1
      have existsBad : ∃ j∈T,bad j w := Classical.byContradiction (fun he =>
        h (mem_filter.mpr ⟨xw,fun j hj bj=>he ⟨j,hj,bj⟩⟩))
      obtain ⟨j,hj,bj⟩ := existsBad
      rcases mem_union.mp (cover hj) with hu|hv
      · exact False.elim ((mem_filter.mp hw).2 j hu bj)
      · exact mem_biUnion.mpr ⟨j,hv,mem_filter.mpr ⟨hw,bj⟩⟩
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_biUnion_le _))

set_option maxHeartbeats 800000 in
/-- Finite asymmetric local lemma, with the sum-of-neighbor-risks
criterion used in the report. Independence is required only from
simultaneous avoidance of nonneighbors. The conclusion is an actual
outcome avoiding every event, not merely the numerical LLL margin. -/
theorem finite_local_lemma_sum {E Ω : Type*} [DecidableEq E] [DecidableEq Ω]
    (J : Finset E) (X : Finset Ω) (bad : E → Ω → Prop)
    (neighbors : E → Finset E) (p : E → ℝ)
    (xn : X.Nonempty)
    (risk : ∀ i∈J,0≤p i ∧ p i≤1/4)
    (localBudget : ∀ i∈J,∑ j∈(neighbors i).filter (fun j=>j∈J),p j≤1/4)
    (indep : ∀ i∈J,∀ U⊆J,i∉U → Disjoint U (neighbors i) →
      ((badAmong X bad U i).card:ℝ)≤p i*(avoidEvents X bad U).card) :
    ∃ w∈X,∀ i∈J,¬bad i w := by
  classical
  have bound (n : ℕ) : ∀ T⊆J,T.card=n →
      0 < (avoidEvents X bad T).card ∧
      ∀ i∈J,i∉T → ((badAmong X bad T i).card:ℝ)≤
        2*p i*(avoidEvents X bad T).card := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T tj tc
      have positive : 0<(avoidEvents X bad T).card := by
        by_cases emp : T.Nonempty
        · obtain ⟨j,jt⟩ := emp
          let U := T.erase j
          have uj : U⊆J := (erase_subset j T).trans tj
          have np : 0<n := tc ▸ card_pos.mpr ⟨j,jt⟩
          have uc : U.card<n := by dsimp [U]; rw [card_erase_of_mem jt,tc]; omega
          have small := ih U.card uc U uj rfl
          have dis : j∉U := by simp [U]
          have b := small.2 j (tj jt) dis
          have cov : T⊆U∪{j} := by
            intro z hz
            by_cases e : z=j
            · simp [e]
            · exact mem_union_left _ (mem_erase.mpr ⟨e,hz⟩)
          have union := avoidance_union_bound X bad T U {j} cov
          simp only [sum_singleton] at union
          have un : (0:ℝ)<(avoidEvents X bad U).card := by exact_mod_cast small.1
          have ur : ((avoidEvents X bad U).card:ℝ)≤
              (avoidEvents X bad T).card+(badAmong X bad U j).card := by exact_mod_cast union
          have half := mul_le_mul_of_nonneg_right (show 2*p j≤1/2 by linarith [(risk j (tj jt)).2]) un.le
          have : (0:ℝ)<(avoidEvents X bad T).card := by linarith only [un,ur,b,half]
          exact_mod_cast this
        · have e : T=∅ := not_nonempty_iff_eq_empty.mp emp
          simpa [e,avoidEvents] using card_pos.mpr xn
      refine ⟨positive,?_⟩
      intro i ij it
      let U := T \ neighbors i
      let V := T ∩ neighbors i
      have ut : U⊆T := sdiff_subset
      have vt : V⊆T := inter_subset_left
      have un : Disjoint U (neighbors i) := by
        apply disjoint_left.mpr
        intro j hj hn
        exact (mem_sdiff.mp hj).2 hn
      have b := indep i ij U (ut.trans tj) (fun hu=>it (ut hu)) un
      have mono : badAmong X bad T i ⊆ badAmong X bad U i :=
        filter_subset_filter _ (avoid_mono X bad ut)
      have bn : ((badAmong X bad T i).card:ℝ)≤p i*(avoidEvents X bad U).card :=
        (by exact_mod_cast card_le_card mono : ((badAmong X bad T i).card:ℝ)≤(badAmong X bad U i).card).trans b
      by_cases ve : V.Nonempty
      · have uc : U.card<n := by
          obtain ⟨j,hj⟩ := ve
          have jt := (mem_inter.mp hj).1
          have jn := (mem_inter.mp hj).2
          have inc : U⊆T.erase j := by
            intro k hk
            refine mem_erase.mpr ⟨?_,ut hk⟩
            intro e
            exact (mem_sdiff.mp hk).2 (e.symm ▸ jn)
          have h := card_le_card inc
          rw [card_erase_of_mem jt,tc] at h
          have np : 0<n := tc ▸ card_pos.mpr ⟨j,jt⟩
          omega
        have small := ih U.card uc U (ut.trans tj) rfl
        have cov : T⊆U∪V := by
          intro j hj
          by_cases nb : j∈neighbors i
          · exact mem_union_right _ (mem_inter.mpr ⟨hj,nb⟩)
          · exact mem_union_left _ (mem_sdiff.mpr ⟨hj,nb⟩)
        have union := avoidance_union_bound X bad T U V cov
        have vr : V⊆(neighbors i).filter (fun j=>j∈J) := by
          intro j hj
          exact mem_filter.mpr ⟨(mem_inter.mp hj).2,tj (vt hj)⟩
        have vb : ∑ j∈V,p j≤1/4 :=
          (sum_le_sum_of_subset_of_nonneg vr
            (fun j hj _=>(risk j (mem_filter.mp hj).2).1)).trans (localBudget i ij)
        have an : (0:ℝ)≤(avoidEvents X bad U).card := by positivity
        have vs : (∑ j∈V,((badAmong X bad U j).card:ℝ))≤
            2*(∑ j∈V,p j)*(avoidEvents X bad U).card := by
          calc
            _ ≤ ∑ j∈V,2*p j*(avoidEvents X bad U).card :=
              sum_le_sum (fun j hj=>small.2 j (tj (vt hj))
                (fun hu=>(mem_sdiff.mp hu).2 (mem_inter.mp hj).2))
            _ = _ := by rw [← sum_mul,← mul_sum]
        have ur : ((avoidEvents X bad U).card:ℝ)≤
            (avoidEvents X bad T).card+∑ j∈V,((badAmong X bad U j).card:ℝ) := by
          exact_mod_cast union
        have half := mul_le_mul_of_nonneg_right (show 2*(∑ j∈V,p j)≤1/2 by linarith) an
        have scale : ((avoidEvents X bad U).card:ℝ)≤2*(avoidEvents X bad T).card := by
          linarith only [vs,ur,half]
        exact bn.trans (by
          have h := mul_le_mul_of_nonneg_left scale (risk i ij).1
          convert h using 1 <;> ring)
      · have eq : U=T := by
          ext j
          simp only [U,mem_sdiff]
          constructor
          · exact And.left
          · intro jt
            exact ⟨jt,fun nb=>ve ⟨j,mem_inter.mpr ⟨jt,nb⟩⟩⟩
        rw [eq] at bn
        exact bn.trans (mul_le_mul_of_nonneg_right (by linarith [(risk i ij).1]) (by positivity))
  obtain ⟨w,hw⟩ := card_pos.mp (bound J.card J Subset.rfl rfl).1
  exact ⟨w,(mem_filter.mp hw).1,(mem_filter.mp hw).2⟩

end Erdos708
