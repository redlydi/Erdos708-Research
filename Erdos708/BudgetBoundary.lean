import Erdos708.CertificateBounds

namespace Erdos708
open Finset
noncomputable section

def cheapFaces (A : Finset ℕ) (x : ℕ → ℝ) (R : ℝ) :=
  A.powerset.filter (fun D => D.sum x ≤ R)

private theorem near_boundary (A : Finset ℕ) (x : ℕ → ℝ) (R b : ℝ)
    (cheap : ∀ i ∈ A, x i ≤ b) (over : R < A.sum x)
    (D : Finset ℕ) (hd : D ∈ cheapFaces A x R) :
    ∃ T ∈ cheapFaces A x R, R-b < T.sum x ∧ D ⊆ T := by
  let S := (cheapFaces A x R).filter fun T => D ⊆ T
  obtain ⟨T,h,m⟩ := S.exists_max_image card ⟨D,mem_filter.mpr ⟨hd,Subset.refl _⟩⟩
  obtain ⟨e,s⟩ := mem_filter.mp h
  obtain ⟨a,l⟩ := mem_filter.mp e
  have sub := mem_powerset.mp a
  have ne : ¬A ⊆ T := fun r => (not_le.mpr over) ((le_of_eq
    (congrArg (fun B : Finset ℕ => B.sum x) (Subset.antisymm r sub))).trans l)
  obtain ⟨i,hi,ni⟩ := not_subset.mp ne
  refine ⟨T,e,?_,s⟩
  by_contra! small
  have add : insert i T ∈ S := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi sub),?_⟩,
      s.trans (subset_insert _ _)⟩
    rw [sum_insert ni]
    linarith [cheap i hi]
  have k := m _ add
  rw [card_insert_of_not_mem ni] at k
  omega

/-- Exact-budget lift, correction bound for a fixed external mask E.
R is its residual budget, c is the coefficient allowance C₁^|E|. -/
theorem slice_boundary (A : Finset ℕ) (x : ℕ → ℝ) (R b c : ℝ) (g : Finset ℕ → ℝ)
    (pc : 0 ≤ c) (cost : ∀ i ∈ A, 0 ≤ x i ∧ x i ≤ b)
    (bound : ∀ D ⊆ A, |g D| ≤ ((D.card:ℝ)+1)*c)
    (zero : R < A.sum x → g A = 0) :
    let F := ∑ D ∈ cheapFaces A x R, maskDelta g D
    (A.sum x ≤ R → F = g A) ∧
    |F - g A| ≤ ∑ T ∈ (cheapFaces A x R).filter (fun T => R-b < T.sum x), 4^T.card*c := by
  intro F
  have exactFit (fit : A.sum x ≤ R) : F = g A := by
    have e : cheapFaces A x R = A.powerset := by
      apply filter_true_of_mem
      intro D h
      exact (sum_le_sum_of_subset_of_nonneg (mem_powerset.mp h)
        (fun i hi _ => (cost i hi).1)).trans fit
    unfold F
    rw [e,mask_interpolation]
  refine ⟨exactFit,?_⟩
  rcases le_or_gt (A.sum x) R with fit|over
  · rw [exactFit fit,sub_self,abs_zero]
    exact sum_nonneg fun _ _ => by positivity
  rw [zero over,sub_zero]
  let S := cheapFaces A x R
  let U := S.filter (fun T => R-b < T.sum x)
  have z (D : Finset ℕ) (h : D ∈ S) :
      |maskDelta g D| ≤ ∑ T ∈ U, if D ⊆ T then (3:ℝ)^D.card*c else 0 := by
    obtain ⟨T,ht,l,k⟩ := near_boundary A x R b (fun i hi => (cost i hi).2) over D h
    have sub := mem_powerset.mp (mem_filter.mp h).1
    have a : T ∈ U := mem_filter.mpr ⟨ht,l⟩
    have t := single_le_sum (f := fun T : Finset ℕ => if D ⊆ T then (3:ℝ)^D.card*c else 0)
      (fun _ _ => by dsimp only; split <;> positivity) a
    dsimp only at t
    rw [if_pos k] at t
    exact (cheap_mask_bound g D c pc (fun E e => bound E (e.trans sub))).trans t
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum z).trans ?_)
  rw [sum_comm]
  refine sum_le_sum fun T h => ?_
  rw [← sum_filter]
  have t : S.filter (· ⊆ T) ⊆ T.powerset := fun _ e => mem_powerset.mpr (mem_filter.mp e).2
  refine (sum_le_sum_of_subset_of_nonneg t (fun _ _ _ => by positivity)).trans ?_
  rw [← sum_mul]
  have e := prod_add (fun _ : ℕ => (3:ℝ)) (fun _ => (1:ℝ)) T
  simp only [prod_const_one,mul_one,prod_const] at e
  rw [← e]
  norm_num

/-- Exact-budget signed envelope, Theorem 1 (2). A and Q are the cheap
and external parts of the queried mask. -/
theorem exact_budget_boundary (A Q : Finset ℕ) (x : ℕ → ℝ) (b C : ℝ)
    (h : Finset ℕ → Finset ℕ → ℝ) (cp : 1 ≤ C)
    (cheap : ∀ i ∈ A, 0 ≤ x i ∧ x i ≤ b) (pos : ∀ i ∈ Q, 0 ≤ x i)
    (bound : ∀ D ⊆ A, ∀ E ⊆ Q, |h D E| ≤ if E = ∅ then (1:ℝ)+D.card else C^E.card)
    (zero : ∀ E ⊆ Q, 1 < A.sum x + E.sum x → h A E = 0) :
    let S := fun E : Finset ℕ => cheapFaces A x (1-E.sum x)
    let F := ∑ E ∈ Q.powerset, ∑ D ∈ S E, maskDelta (fun T => h T E) D
    let H := ∑ E ∈ Q.powerset, h A E
    (A.sum x + Q.sum x ≤ 1 → F = H) ∧
    |F-H| ≤ ∑ E ∈ Q.powerset, ∑ D ∈ (S E).filter (fun D => 1-E.sum x-b < D.sum x),
      4^D.card*C^E.card := by
  intro S F H
  have step (E : Finset ℕ) (e : E ∈ Q.powerset) :=
    slice_boundary A x (1-E.sum x) b (C^E.card) (fun T => h T E)
      (by positivity) cheap (by
        intro D sub
        apply (bound D sub E (mem_powerset.mp e)).trans
        split
        · next eq => simp [eq,add_comm]
        · exact le_mul_of_one_le_left (by positivity) (by simp))
      (fun l => zero E (mem_powerset.mp e) (by linarith))
  constructor
  · intro fit
    apply sum_congr rfl
    intro E e
    apply (step E e).1
    linarith [sum_le_sum_of_subset_of_nonneg (mem_powerset.mp e) (fun i g _ => pos i g)]
  · unfold F H
    rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun E e => (step E e).2)


/-- Signed coefficient after the single boundary correction, including
the empty pair of masks. Infeasible pairs have coefficient zero. -/
theorem budget_coefficient (D E : Finset ℕ) (x : ℕ → ℝ) (b C : ℝ)
    (h : Finset ℕ → ℝ) (cp : 1 ≤ C) (bp : b < 1)
    (bound : ∀ A ⊆ D, |h A| ≤ if E = ∅ then (1:ℝ)+A.card else C^E.card) :
    |if D.sum x + E.sum x ≤ 1 then
        maskDelta h D - (if 1-b < D.sum x + E.sum x then 4^D.card*C^E.card else 0)
      else 0| ≤ (max 7 (2*C))^(D.card+E.card) := by
  have pos : 0 < C := by linarith
  have f := cheap_mask_bound h D (C^E.card) (by positivity) (by
    intro A sub
    apply (bound A sub).trans
    split
    · next e => simp [e,add_comm]
    · exact le_mul_of_one_le_left (by positivity) (by simp))
  split
  case isFalse => rw [abs_zero]; positivity
  by_cases z : D = ∅ ∧ E = ∅
  · obtain ⟨rfl,rfl⟩ := z
    simpa [not_lt.mpr (sub_nonneg.mpr bp.le)] using f
  have upper : |maskDelta h D - (if 1-b < D.sum x + E.sum x then 4^D.card*C^E.card else 0)| ≤
      (3^D.card+4^D.card)*C^E.card := by
    rw [add_mul]
    refine (abs_sub _ _).trans (add_le_add f ?_)
    split
    · exact (abs_of_nonneg (by positivity)).le
    · rw [abs_zero]; positivity
  refine upper.trans ?_
  rw [pow_add]
  by_cases d : D.card = 0
  · have e : 1 ≤ E.card := card_pos.mpr (nonempty_iff_ne_empty.mpr
      (fun a => z ⟨card_eq_zero.mp d,a⟩))
    rw [d,pow_zero,pow_zero,pow_zero,one_mul,one_add_one_eq_two]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ 2*C) (le_max_right 7 _) _)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) e) (by positivity)
  · have h7 : (3:ℝ)^D.card + 4^D.card ≤ 7^D.card := by
      simpa only [show (3:ℝ)+4 = 7 by norm_num] using pow_add_pow_le (by norm_num : (0:ℝ) ≤ 3) (by norm_num : (0:ℝ) ≤ 4) d
    exact mul_le_mul (h7.trans (pow_le_pow_left₀ (by norm_num) (le_max_left _ _) _))
      (pow_le_pow_left₀ pos.le (le_trans (by linarith : C ≤ 2*C) (le_max_right _ _)) _)
      (by positivity) (by positivity)

/-- Equation (2) gives a single corrected target minorant. The slice
hypothesis is the upper bound on H in the original Theorem 1. -/
theorem exact_budget_minorant (A Q : Finset ℕ) (x : ℕ → ℝ) (b C U : ℝ)
    (h : Finset ℕ → Finset ℕ → ℝ) (cp : 1 ≤ C)
    (cheap : ∀ i ∈ A, 0 ≤ x i ∧ x i ≤ b) (pos : ∀ i ∈ Q, 0 ≤ x i)
    (bound : ∀ D ⊆ A, ∀ E ⊆ Q, |h D E| ≤ if E = ∅ then (1:ℝ)+D.card else C^E.card)
    (zero : ∀ E ⊆ Q, 1 < A.sum x + E.sum x → h A E = 0)
    (target : ∑ E ∈ Q.powerset, h A E ≤ U) :
    let S := fun E : Finset ℕ => cheapFaces A x (1-E.sum x)
    (∑ E ∈ Q.powerset, ∑ D ∈ S E, maskDelta (fun T => h T E) D) -
      (∑ E ∈ Q.powerset, ∑ D ∈ (S E).filter (fun D => 1-E.sum x-b < D.sum x),
        4^D.card*C^E.card) ≤ U := by
  dsimp only
  have l := (abs_le.mp (exact_budget_boundary A Q x b C h cp cheap pos bound zero).2).2
  linarith only [l,target]

end
end Erdos708
