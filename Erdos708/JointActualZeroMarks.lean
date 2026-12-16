import Erdos708.JointActualHinges

namespace Erdos708
open Finset
noncomputable section

/-!
Source: `reports/05-global/erdos708-stage4-joint-threshold-duality.md`,
§3, line 47. Inactive primes receive price zero. The two identities here
justify passing from an arbitrary active subset to the full prime band
on both sides of the original comparison.
-/

private theorem joint_actual_bernoulli_insert (Q : Finset ℕ) (q : ℕ) (hq : q ∉ Q)
    (r : ℕ → ℝ) (f : Finset ℕ → ℝ)
    (zero : ∀ B ⊆ Q, f (insert q B) = f B) :
    (∑ B ∈ (insert q Q).powerset, jointBernoulliMass (insert q Q) r B*f B) =
      ∑ B ∈ Q.powerset, jointBernoulliMass Q r B*f B := by
  classical
  rw [sum_powerset_insert hq]
  have pair (B : Finset ℕ) (hb : B ∈ Q.powerset) :
      jointBernoulliMass (insert q Q) r B*f B +
        jointBernoulliMass (insert q Q) r (insert q B)*f (insert q B) =
      jointBernoulliMass Q r B*f B := by
    have sub := mem_powerset.mp hb
    have qb : q ∉ B := fun h => hq (sub h)
    have qdiff : q ∉ Q\B := fun h => hq (mem_sdiff.mp h).1
    have diff : (insert q Q)\(insert q B) = Q\B := by
      rw [insert_sdiff_insert,sdiff_insert_of_not_mem hq]
    rw [zero B sub]
    unfold jointBernoulliMass
    rw [insert_sdiff_of_not_mem Q qb,diff,prod_insert qdiff,prod_insert qb]
    ring
  rw [← sum_add_distrib]
  exact sum_congr rfl pair

/-- Projecting the full independent law to the active labels gives the
original independent law. No nonnegativity or independence assumption is
hidden in this finite product identity. -/
theorem joint_actual_bernoulli_active_projection (P Q : Finset ℕ) (sub : P ⊆ Q)
    (r : ℕ → ℝ) (f : Finset ℕ → ℝ) :
    (∑ B ∈ Q.powerset, jointBernoulliMass Q r B*f (B ∩ P)) =
      ∑ B ∈ P.powerset, jointBernoulliMass P r B*f B := by
  classical
  have extend (R : Finset ℕ) (dis : Disjoint P R) :
      (∑ B ∈ (P ∪ R).powerset, jointBernoulliMass (P ∪ R) r B*f (B ∩ P)) =
        ∑ B ∈ P.powerset, jointBernoulliMass P r B*f B := by
    induction R using Finset.induction_on with
    | empty =>
      simp only [union_empty]
      apply sum_congr rfl
      intro B hb
      rw [inter_eq_left.mpr (mem_powerset.mp hb)]
    | @insert q R hq ih =>
      have qp : q ∉ P := fun h => (disjoint_left.mp dis) h (mem_insert_self _ _)
      have dr : Disjoint P R := disjoint_left.mpr fun p hp hr =>
        (disjoint_left.mp dis) hp (mem_insert_of_mem hr)
      have qu : q ∉ P ∪ R := by simpa only [mem_union,not_or] using And.intro qp hq
      have un : P ∪ insert q R = insert q (P ∪ R) := by
        ext p
        simp only [mem_union,mem_insert]
        tauto
      rw [un,joint_actual_bernoulli_insert (P ∪ R) q qu r (fun B => f (B ∩ P))]
      · exact ih dr
      · intro B _
        congr 1
        ext p
        simp only [mem_inter,mem_insert]
        constructor
        · rintro ⟨hp|hp,hP⟩
          · exact (qp (hp ▸ hP)).elim
          · exact ⟨hp,hP⟩
        · intro h
          exact ⟨Or.inr h.1,h.2⟩
  simpa only [union_sdiff_of_subset sub] using extend (Q\P) disjoint_sdiff

theorem joint_actual_zero_mark_load (P B : Finset ℕ) (w : ℕ → ℝ) :
    (∑ p ∈ B, if p ∈ P then w p else 0) = (B ∩ P).sum w := by
  classical
  rw [← sum_filter]
  congr 1
  ext p
  simp only [mem_filter,mem_inter]

/-- Assigning zero to inactive prices preserves the actual independent
hinge expectation, including all infeasible target masks. -/
theorem joint_actual_zero_mark_independent_hinge (P Q : Finset ℕ) (sub : P ⊆ Q)
    (w r : ℕ → ℝ) (d : ℝ) :
    (∑ B ∈ Q.powerset, jointBernoulliMass Q r B *
      max ((∑ p ∈ B, if p ∈ P then w p else 0)-d) 0) =
    (∑ B ∈ P.powerset, jointBernoulliMass P r B * max (B.sum w-d) 0) := by
  simp_rw [joint_actual_zero_mark_load]
  exact joint_actual_bernoulli_active_projection P Q sub r (fun B => max (B.sum w-d) 0)

private theorem joint_actual_delta_zero_coordinate (f : Finset ℕ → ℝ)
    (D : Finset ℕ) (q : ℕ) (hq : q ∈ D)
    (zero : ∀ B ⊆ D.erase q, f (insert q B) = f B) : maskDelta f D = 0 := by
  classical
  let T := D.erase q
  have qt : q ∉ T := not_mem_erase _ _
  have dt : D = insert q T := (insert_erase hq).symm
  rw [dt]
  unfold maskDelta
  rw [sum_powerset_insert qt,← sum_add_distrib]
  apply sum_eq_zero
  intro B hb
  have bs : B ⊆ T := mem_powerset.mp hb
  have qb : q ∉ B := fun h => qt (bs h)
  have le := card_le_card bs
  rw [zero B bs,card_insert_of_not_mem qt,card_insert_of_not_mem qb,
    Nat.add_sub_add_right,show T.card+1-B.card = T.card-B.card+1 by omega,pow_succ]
  ring

/-- Every coefficient involving an inactive prime vanishes after zero
marking, even when its product is feasible. -/
theorem joint_actual_zero_mark_delta (P D : Finset ℕ) (w : ℕ → ℝ) (d : ℝ)
    (inactive : ¬D ⊆ P) :
    maskDelta (fun B => max ((∑ p ∈ B, if p ∈ P then w p else 0)-d-1) 0) D = 0 := by
  classical
  have ex : ∃ q ∈ D, q ∉ P := by
    by_contra h
    apply inactive
    intro q hq
    by_contra qp
    exact h ⟨q,hq,qp⟩
  obtain ⟨q,hq,qp⟩ := ex
  apply joint_actual_delta_zero_coordinate _ D q hq
  intro B bs
  have qb : q ∉ B := fun h => (not_mem_erase q D) (bs h)
  rw [sum_insert qb,if_neg qp,zero_add]

/-- The feasible inverse functional is also unchanged by extending
the prices by zero to the full prime band. This is an exact identity,
so no extra error enters the arithmetic subsequence argument. -/
theorem joint_actual_zero_mark_inverse_hinge (P Q : Finset ℕ) (sub : P ⊆ Q)
    (w : ℕ → ℝ) (d : ℝ) (N : ℕ) :
    (∑ D ∈ Q.powerset.filter (fun D => D.prod id ≤ N),
      maskDelta (fun B => max ((∑ p ∈ B, if p ∈ P then w p else 0)-d-1) 0) D /
        ((D.prod id:ℕ):ℝ)) =
    (∑ D ∈ P.powerset.filter (fun D => D.prod id ≤ N),
      maskDelta (fun B => max (B.sum w-d-1) 0) D / ((D.prod id:ℕ):ℝ)) := by
  classical
  let L := fun B : Finset ℕ => max (B.sum w-d-1) 0
  let L₀ := fun B : Finset ℕ => max ((∑ p ∈ B, if p ∈ P then w p else 0)-d-1) 0
  have agree (D : Finset ℕ) (ds : D ⊆ P) : maskDelta L₀ D = maskDelta L D := by
    unfold maskDelta
    apply sum_congr rfl
    intro B hb
    have load : (∑ p ∈ B, if p ∈ P then w p else 0) = B.sum w :=
      sum_congr rfl fun p hp => if_pos (ds (mem_powerset.mp hb hp))
    have eq : L₀ B = L B := by
      dsimp [L₀,L]
      rw [load]
    rw [eq]
  have sets : P.powerset.filter (fun D => D.prod id ≤ N) ⊆
      Q.powerset.filter (fun D => D.prod id ≤ N) := by
    intro D hd
    obtain ⟨hs,hf⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hs).trans sub),hf⟩
  change (∑ D ∈ Q.powerset.filter (fun D => D.prod id ≤ N),
      maskDelta L₀ D/((D.prod id:ℕ):ℝ)) = _
  calc
    _ = ∑ D ∈ P.powerset.filter (fun D => D.prod id ≤ N),
        maskDelta L₀ D/((D.prod id:ℕ):ℝ) := by
      symm
      apply sum_subset sets
      intro D hd hout
      have notsub : ¬D ⊆ P := fun hs => hout
        (mem_filter.mpr ⟨mem_powerset.mpr hs,(mem_filter.mp hd).2⟩)
      rw [joint_actual_zero_mark_delta P D w d notsub,zero_div]
    _ = _ := sum_congr rfl fun D hd => by
      rw [agree D (mem_powerset.mp (mem_filter.mp hd).1)]

end
end Erdos708
