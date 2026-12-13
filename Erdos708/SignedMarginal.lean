import Erdos708.Interpolation

namespace Erdos708
open Finset
noncomputable section

def orderedPairs (S : Finset ℕ) (a : ℕ → ℝ) :=
  ∑ j ∈ S, ∑ i ∈ S.filter (· < j), a i * a j

private theorem bonferroni (S : Finset ℕ) (a : ℕ → ℝ) (A : ℝ) (ap : 0 ≤ A)
    (h : ∀ i ∈ S, 0 ≤ a i ∧ a i ≤ A) :
    0 ≤ orderedPairs S a ∧ S.sum a - orderedPairs S a / A ≤ A := by
  induction S using Finset.induction_on_max with
  | h0 => simpa [orderedPairs] using ap
  | @step j S hj ih =>
    have nj : j ∉ S := fun g => lt_irrefl j (hj _ g)
    obtain ⟨l,u⟩ := h j (mem_insert_self _ _)
    have hs := fun i (g : i ∈ S) => h i (mem_insert_of_mem g)
    obtain ⟨p,b⟩ := ih hs
    have e : orderedPairs (insert j S) a = S.sum a * a j + orderedPairs S a := by
      unfold orderedPairs
      rw [sum_insert nj,filter_insert,if_neg (lt_irrefl _),filter_true_of_mem hj,sum_mul]
      congr 1
      exact sum_congr rfl fun i g => by rw [filter_insert,if_neg (not_lt.mpr (hj i g).le)]
    rw [e,sum_insert nj]
    have sn := sum_nonneg (s := S) (fun i g => (hs i g).1)
    refine ⟨add_nonneg (mul_nonneg sn l) p,?_⟩
    rcases ap.eq_or_lt with z|pos
    · have v : S.sum a = 0 := sum_eq_zero fun i g =>
        le_antisymm ((hs i g).2.trans z.ge) (hs i g).1
      simp [← z,v,show a j = 0 by linarith]
    rw [sub_le_iff_le_add',← sub_le_iff_le_add, le_div_iff₀ pos]
    have old := (le_div_iff₀ pos).mp (show S.sum a-A ≤ orderedPairs S a / A by linarith)
    rcases le_total (S.sum a) A with x|x
    · nlinarith [mul_nonneg (sub_nonneg.mpr x) (sub_nonneg.mpr u)]
    · nlinarith [mul_le_mul_of_nonneg_right x l]

def signedBracket (S : Finset ℕ) (w : ℕ → ℝ) (d : ℝ) (q : ℕ) :=
  let A := min d (w q)
  let a := fun i => min A (max (w i - max (d-w q) 0) 0)
  max (w q-d) 0 + S.sum a - orderedPairs S a / A

private theorem bracket_le (B S : Finset ℕ) (w : ℕ → ℝ) (d : ℝ) (q : ℕ)
    (sub : S ⊆ B) (p : ∀ i ∈ B, 0 ≤ w i) (dp : 0 ≤ d) (qp : 0 ≤ w q) :
    signedBracket S w d q ≤ max (w q+B.sum w-d) 0 - max (B.sum w-d) 0 := by
  let A := min d (w q)
  let t := max (d-w q) 0
  let a := fun i => min A (max (w i-t) 0)
  have ap : 0 ≤ A := le_min dp qp
  have tp : 0 ≤ t := le_max_right _ _
  have h (i : ℕ) (_ : i ∈ S) : 0 ≤ a i ∧ a i ≤ A :=
    ⟨le_min ap (le_max_right _ _),min_le_left _ _⟩
  obtain ⟨nn,cap⟩ := bonferroni S a A ap h
  have budget : S.sum a ≤ max (B.sum w-t) 0 := by
    by_cases z : ∀ i ∈ S, a i = 0
    · rw [sum_eq_zero z]; exact le_max_right _ _
    push_neg at z
    obtain ⟨i,hi,ne⟩ := z
    have pos := lt_of_le_of_ne (h i hi).1 (Ne.symm ne)
    have r : a i ≤ w i-t := by
      have k : a i ≤ max (w i-t) 0 := min_le_right _ _
      exact (le_max_iff.mp k).resolve_right (not_le.mpr pos)
    have m : (S.erase i).sum a ≤ (S.erase i).sum w := by
      apply sum_le_sum
      intro j g
      exact (min_le_right _ _).trans (max_le (sub_le_self _ tp) (p j (sub (mem_erase.mp g).2)))
    have c := sum_le_sum_of_subset_of_nonneg sub (fun j g _ => p j g)
    apply le_trans _ (le_max_left _ _)
    linarith [add_sum_erase S a hi,add_sum_erase S w hi]
  have v : S.sum a - orderedPairs S a / A ≤ min A (max (B.sum w-t) 0) :=
    le_min cap ((sub_le_self _ (div_nonneg nn ap)).trans budget)
  change max (w q-d) 0 + S.sum a - orderedPairs S a / A ≤ _
  rw [add_sub_assoc]
  refine (add_le_add_left v _).trans ?_
  have m := sum_nonneg p
  unfold A t
  simp only [max_def,min_def]
  split_ifs <;> linarith

/-- Signed four-factor report, Lemma 1. C q can be the compatible
predecessors in (3). No rank or feasibility assumption on the target. -/
theorem signed_marginal_minorant (B : Finset ℕ) (C : ℕ → Finset ℕ)
    (w : ℕ → ℝ) (d : ℝ) (dp : 0 ≤ d) (p : ∀ i ∈ B, 0 ≤ w i)
    (pred : ∀ q ∈ B, ∀ i ∈ C q, i < q) :
    (∑ q ∈ B, signedBracket (B ∩ C q) w d q) ≤ max (B.sum w-d) 0 := by
  induction B using Finset.induction_on_max with
  | h0 => simp
  | @step q B h ih =>
    have nq : q ∉ B := fun g => lt_irrefl q (h _ g)
    have sub := subset_insert q B
    have pp := fun i (g : i ∈ B) => p i (sub g)
    have eq (i : ℕ) (g : i ∈ insert q B) : insert q B ∩ C i = B ∩ C i := by
      have ne : q ∉ C i := fun m => (not_lt_of_ge (show i ≤ q by
        rcases mem_insert.mp g with rfl|a
        · exact le_rfl
        · exact (h _ a).le)) (pred i g q m)
      ext j
      by_cases e : j = q <;> simp [e,ne]
    rw [sum_insert nq,sum_insert nq,eq q (mem_insert_self _ _)]
    have e := sum_congr (s₁ := B) (s₂ := B) rfl
      (f := fun i => signedBracket (insert q B ∩ C i) w d i)
      (g := fun i => signedBracket (B ∩ C i) w d i)
      (fun i g => by dsimp only; rw [eq i (sub g)])
    rw [e]
    linarith only [ih pp (fun i g => pred i (sub g)),bracket_le B (B ∩ C q) w d q
      inter_subset_left pp dp (p q (mem_insert_self _ _))]

end
end Erdos708
