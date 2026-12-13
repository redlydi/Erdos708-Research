import Erdos708.Deletion
import Erdos708.Interpolation

namespace Erdos708
open Finset

private theorem hinge_union (C D : Finset ℕ) (w : ℕ → ℝ) (d : ℝ)
    (p : ∀ i, 0 ≤ w i) (small : (C ∩ D).sum w ≤ d) :
    max (C.sum w-d) 0 + max (D.sum w-d) 0 ≤ max ((C ∪ D).sum w-d) 0 := by
  have mono (A : Finset ℕ) (h : A ⊆ C ∪ D) :=
    sum_le_sum_of_subset_of_nonneg h (fun i _ _ => p i)
  have e : (C ∪ D).sum w + (C ∩ D).sum w = C.sum w + D.sum w := sum_union_inter
  have a := mono C subset_union_left
  have b := mono D subset_union_right
  simp only [max_def]
  split_ifs <;> linarith

private theorem block_hinges (J : Finset ℕ) (P : ℕ → Finset ℕ)
    (w : ℕ → ℝ) (d : ℝ) (dp : 0 ≤ d) (p : ∀ i, 0 ≤ w i)
    (ov : ∀ j ∈ J, (P j ∩ (J.filter (· < j)).biUnion P).sum w ≤ d) :
    ∑ j ∈ J, max ((P j).sum w-d) 0 ≤ max ((J.biUnion P).sum w-d) 0 := by
  induction J using Finset.induction_on_max with
  | h0 => simp
  | @step j J hj ih =>
    have nj : j ∉ J := fun h => lt_irrefl j (hj j h)
    have s := ov j (mem_insert_self _ _)
    rw [filter_insert,if_neg (lt_irrefl _),filter_true_of_mem hj] at s
    have h := ih (by
      intro i hi
      have a := ov i (mem_insert_of_mem hi)
      rw [filter_insert,if_neg (not_lt.mpr (hj i hi).le)] at a
      exact a)
    have e : (insert j J).biUnion P = P j ∪ J.biUnion P := by ext; simp
    rw [sum_insert nj,e]
    exact (add_le_add_left h _).trans (hinge_union _ _ _ _ p s)

/-- Global high-moment cone, Theorem 3. Coefficients are extended by zero
off each block. K is the downward closed family of feasible masks. -/
theorem global_certificate_gluing (J : Finset ℕ) (P : ℕ → Finset ℕ)
    (K : Finset (Finset ℕ)) (w : ℕ → ℝ) (d : ℝ) (dp : 0 ≤ d) (p : ∀ i, 0 ≤ w i)
    (down : ∀ B ∈ K, ∀ D ⊆ B, D ∈ K)
    (ov : ∀ j ∈ J, (P j ∩ (J.filter (· < j)).biUnion P).sum w ≤ d)
    (cover : ∀ B ∈ K, d < B.sum w → ∃ j ∈ J, B ⊆ P j)
    (a : ℕ → Finset ℕ → ℝ)
    (supp : ∀ j ∈ J, ∀ D, a j D ≠ 0 → D.Nonempty ∧ D ∈ K ∧ D ⊆ P j)
    (upper : ∀ j ∈ J, ∀ B ⊆ P j, booleanValue (a j) B ≤ max (B.sum w-d) 0)
    (lower : ∀ j ∈ J, ∀ B ∈ K, B ⊆ P j →
      max (B.sum w-1-d) 0 ≤ booleanValue (a j) B) :
    let g := fun D => ∑ j ∈ J, a j D
    (∀ D, g D ≠ 0 → D.Nonempty ∧ D ∈ K) ∧
    (∀ B, booleanValue g B ≤ max (B.sum w-d) 0) ∧
    ∀ B ∈ K, max (B.sum w-1-d) 0 ≤ booleanValue g B := by
  intro g
  have eval (B : Finset ℕ) :
      booleanValue g B = ∑ j ∈ J, booleanValue (a j) (B ∩ P j) := by
    unfold booleanValue g
    rw [sum_comm]
    apply sum_congr rfl
    intro j h
    symm
    refine sum_subset (fun D e => mem_powerset.mpr ((mem_powerset.mp e).trans inter_subset_left)) ?_
    intro D e ne
    by_contra nz
    exact ne (mem_powerset.mpr (subset_inter (mem_powerset.mp e) (supp j h D nz).2.2))
  refine ⟨?_,?_,?_⟩
  · intro D h
    obtain ⟨j,hj,e⟩ := exists_ne_zero_of_sum_ne_zero h
    exact ⟨(supp j hj D e).1,(supp j hj D e).2.1⟩
  · intro B
    rw [eval]
    let T := fun j => B ∩ P j
    have o (j : ℕ) (h : j ∈ J) : (T j ∩ (J.filter (· < j)).biUnion T).sum w ≤ d := by
      refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => p i)) (ov j h)
      intro i hi
      obtain ⟨x,y⟩ := mem_inter.mp hi
      obtain ⟨k,hk,z⟩ := mem_biUnion.mp y
      exact mem_inter.mpr ⟨(mem_inter.mp x).2,mem_biUnion.mpr ⟨k,hk,(mem_inter.mp z).2⟩⟩
    refine (sum_le_sum fun j h => upper j h (T j) inter_subset_right).trans
      ((block_hinges J T w d dp p o).trans (max_le_max ?_ le_rfl))
    apply sub_le_sub_right
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => p i)
    intro i hi
    obtain ⟨j,_,h⟩ := mem_biUnion.mp hi
    exact (mem_inter.mp h).1
  · intro B h
    rw [eval]
    have nn (j : ℕ) (hj : j ∈ J) : 0 ≤ booleanValue (a j) (B ∩ P j) :=
      (le_max_right _ _).trans (lower j hj _ (down B h _ inter_subset_left) inter_subset_right)
    by_cases t : d < B.sum w
    · obtain ⟨j,hj,sub⟩ := cover B h t
      have x := single_le_sum nn hj
      rw [inter_eq_left.mpr sub] at x
      exact (lower j hj B h sub).trans x
    · rw [max_eq_right (by linarith : B.sum w-1-d ≤ 0)]
      exact sum_nonneg nn

end Erdos708
