import Erdos708.MomentDuality
import Erdos708.Prices
import Erdos708.CertificateBounds

namespace Erdos708
open Finset

-- Number the low masks in nondecreasing cardinality. Inclusion has unit
-- diagonal and is zero when the column index is smaller than the row index.
private theorem triangular_signed_completion (J : Finset ℕ) (I : ℕ → ℕ → ℝ)
    (diag : ∀ i, I i i = 1) (tri : ∀ i j, j < i → I i j = 0) :
    ∀ δ : ℕ → ℝ, ∃ c : ℕ → ℝ, ∀ i ∈ J, (∑ j ∈ J, I i j*c j) = δ i := by
  induction J using Finset.induction_on_max with
  | h0 =>
    intro δ
    exact ⟨0,by simp⟩
  | @step j J hj ih =>
    intro δ
    have nj : j ∉ J := fun h => lt_irrefl j (hj j h)
    obtain ⟨c,hc⟩ := ih (fun i => δ i-I i j*δ j)
    let a := fun i => if i=j then δ j else c i
    refine ⟨a,?_⟩
    intro i hi
    rw [sum_insert nj]
    have aa : (∑ k ∈ J, I i k*a k) = ∑ k ∈ J, I i k*c k := by
      apply sum_congr rfl
      intro k hk
      simp [a,ne_of_lt (hj k hk)]
    rw [aa]
    rcases mem_insert.mp hi with e|e
    · subst i
      simp only [a,if_pos rfl,diag,one_mul]
      have z : (∑ k ∈ J, I j k*c k) = 0 := by
        apply sum_eq_zero
        intro k hk
        rw [tri j k (hj k hk),zero_mul]
      rw [z,add_zero]
    · rw [hc i e]
      simp only [a,if_pos rfl]
      ring

theorem low_moment_completion (J : Finset ℕ) (I : ℕ → ℕ → ℝ)
    (diag : ∀ i, I i i = 1) (tri : ∀ i j, j < i → I i j = 0)
    (δ : ℕ → ℝ) :
    ∃ lam κ : ℕ → ℝ, (∀ i, 0 ≤ lam i ∧ 0 ≤ κ i) ∧
      (∀ i ∉ J, lam i = 0 ∧ κ i = 0) ∧
      (∀ i ∈ J, (∑ j ∈ J, I i j*(lam j-κ j)) = δ i) ∧
      (∀ i, (∀ j ∈ J, I i j = 0) →
        (∑ j ∈ J, I i j*lam j) = 0 ∧ (∑ j ∈ J, I i j*κ j) = 0) := by
  obtain ⟨c,hc⟩ := triangular_signed_completion J I diag tri δ
  let l := fun i => if i ∈ J then max (c i) 0 else 0
  let k := fun i => if i ∈ J then max (-c i) 0 else 0
  refine ⟨l,k,?_,?_,?_,?_⟩
  · intro i
    dsimp [l,k]
    by_cases hi : i ∈ J <;> simp [hi,le_max_right]
  · intro i hi
    simp [l,k,hi]
  · intro i hi
    rw [← hc i hi]
    apply sum_congr rfl
    intro j hj
    simp only [l,k,if_pos hj]
    have e : max (c j) 0-max (-c j) 0 = c j := by
      simp only [max_def]
      split_ifs <;> linarith
    rw [e]
  · intro i hi
    constructor <;> apply sum_eq_zero <;> intro j hj <;> rw [hi j hj,zero_mul]

theorem residual_hinge_split (x v : ℝ) (xp : 0 ≤ x) (vp : 0 ≤ v) :
    max (x+v-1) 0 = max (v-1) 0 + max (x-max (1-v) 0) 0 := by
  simp only [max_def]
  split_ifs <;> linarith

theorem canonical_objective_cap (A J : Finset ℕ) (X : ℕ → ℝ) (sub : A ⊆ J) :
    objective A J X =
      (∑ a ∈ A, min (X a) 1) - ∑ b ∈ J \ A, max (X b-1) 0 := by
  unfold objective
  rw [← sum_sdiff (f := fun b => max (X b-1) 0) sub]
  have e : (∑ a ∈ A, X a) - ∑ a ∈ A, max (X a-1) 0 =
      ∑ a ∈ A, min (X a) 1 := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro a ha
    simp only [max_def,min_def]
    split_ifs <;> linarith
  linarith only [e]

theorem group_level_deficit (S L : Finset ℕ) (hasLevel : ℕ → ℕ → Bool) :
    let m := fun q => ((S.filter (fun i => hasLevel i q = true)).card : ℝ)
    let R := L.filter (fun q => 0 < m q)
    (∑ q ∈ L, max (m q-1) 0) = (∑ q ∈ L, m q) - R.card := by
  intro m R
  have count : (R.card:ℝ) = ∑ q ∈ L, if 0 < m q then (1:ℝ) else 0 := by
    unfold R
    rw [← sum_filter]
    simp
  rw [count,← sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  have nn : 0 ≤ m q := by unfold m; positivity
  by_cases h : 0 < m q
  · have one : 1 ≤ m q := by
      unfold m at h ⊢
      exact_mod_cast (show 1 ≤ (S.filter (fun i => hasLevel i q = true)).card by
        exact Nat.succ_le_iff.mpr (by exact_mod_cast h))
    rw [if_pos h,max_eq_left (by linarith)]
  · have z : m q = 0 := le_antisymm (le_of_not_gt h) nn
    rw [if_neg h,z]
    norm_num

theorem group_common_level_loss (S L C : Finset ℕ) (hasLevel : ℕ → ℕ → Bool)
    (sub : C ⊆ L) (nonempty : S.Nonempty)
    (common : ∀ q ∈ C, ∀ i ∈ S, hasLevel i q = true) :
    (C.card:ℝ)*((S.card:ℝ)-1) ≤
      ∑ q ∈ L, max (((S.filter (fun i => hasLevel i q = true)).card : ℝ)-1) 0 := by
  have one : (1:ℝ) ≤ S.card := by exact_mod_cast (card_pos.mpr nonempty)
  have e : (∑ q ∈ C, max (((S.filter (fun i => hasLevel i q = true)).card : ℝ)-1) 0) =
      (C.card:ℝ)*((S.card:ℝ)-1) := by
    calc
      _ = ∑ _q ∈ C, ((S.card:ℝ)-1) := by
        apply sum_congr rfl
        intro q hq
        rw [filter_true_of_mem (common q hq),max_eq_left (by linarith)]
      _ = _ := by simp [nsmul_eq_mul] <;> ring
  rw [← e]
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => le_max_right _ _)

end Erdos708
