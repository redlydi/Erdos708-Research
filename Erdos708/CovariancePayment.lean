import Erdos708.FractionalVariance

namespace Erdos708
open Finset
variable {ι : Type*}

theorem finite_centered_quadratic (S : Finset ι) (P : Finset ℕ)
    (μ : ι → ℝ) (X : ι → ℕ → ℝ) (w a : ℕ → ℝ)
    (pos : ∀ ω ∈ S, 0 ≤ μ ω) :
    0 ≤ ∑ i ∈ P, ∑ j ∈ P, a i*a j*
      (∑ ω ∈ S, μ ω*(X ω i-w i)*(X ω j-w j)) := by
  let F := fun ω i => a i*(X ω i-w i)
  have eq : (∑ ω ∈ S, μ ω*(∑ i ∈ P, F ω i)^2) =
      ∑ i ∈ P, ∑ j ∈ P, a i*a j*
        (∑ ω ∈ S, μ ω*(X ω i-w i)*(X ω j-w j)) := by
    calc
      _ = ∑ ω ∈ S, ∑ i ∈ P, ∑ j ∈ P, μ ω*F ω i*F ω j := by
        apply sum_congr rfl
        intro ω hω
        calc
          _ = μ ω*(∑ i ∈ P, F ω i*(∑ j ∈ P, F ω j)) := by rw [pow_two,sum_mul]
          _ = ∑ i ∈ P, μ ω*(F ω i*(∑ j ∈ P, F ω j)) := by rw [mul_sum]
          _ = _ := by
            apply sum_congr rfl
            intro i hi
            rw [← mul_assoc,mul_sum]
      _ = ∑ i ∈ P, ∑ ω ∈ S, ∑ j ∈ P, μ ω*F ω i*F ω j := sum_comm
      _ = ∑ i ∈ P, ∑ j ∈ P, ∑ ω ∈ S, μ ω*F ω i*F ω j := by
        apply sum_congr rfl
        intro i hi
        rw [sum_comm]
      _ = _ := by
        apply sum_congr rfl
        intro i hi
        apply sum_congr rfl
        intro j hj
        rw [mul_sum]
        apply sum_congr rfl
        intro ω hω
        dsimp [F]
        ring
  rw [← eq]
  exact sum_nonneg fun ω hω => mul_nonneg (pos ω hω) (sq_nonneg _)

theorem covariance_pair_budget (P : Finset ℕ) (F : ℕ → ℕ → ℝ)
    (sym : ∀ i ∈ P, ∀ j ∈ P, F i j = F j i)
    (quad : 0 ≤ ∑ i ∈ P, ∑ j ∈ P, F i j) :
    (∑ i ∈ P, ∑ j ∈ P, if i<j then -F i j else 0) ≤
      (∑ i ∈ P, F i i)/2 := by
  have row (i : ℕ) (hi : i ∈ P) :
      (∑ j ∈ P, F i j) = F i i +
        (∑ j ∈ P, if i<j then F i j else 0) +
        ∑ j ∈ P, if j < i then F i j else 0 := by
    have e : (∑ j ∈ P, F i j) =
        ∑ j ∈ P, ((if j=i then F i j else 0) +
          (if i<j then F i j else 0) + (if j < i then F i j else 0)) := by
      apply sum_congr rfl
      intro j hj
      rcases lt_trichotomy i j with h|h|h
      · simp [h,h.ne,ne_of_gt h,not_lt_of_ge h.le]
      · subst j
        simp
      · simp [h,h.ne,ne_of_gt h,not_lt_of_ge h.le]
    rw [e,sum_add_distrib,sum_add_distrib]
    simp [hi]
  have e : (∑ i ∈ P, ∑ j ∈ P, F i j) =
      (∑ i ∈ P, F i i)+(∑ i ∈ P, ∑ j ∈ P, if i<j then F i j else 0)+
      ∑ i ∈ P, ∑ j ∈ P, if j < i then F i j else 0 := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl row
  have symmetry : (∑ i ∈ P, ∑ j ∈ P, if j < i then F i j else 0) =
      ∑ i ∈ P, ∑ j ∈ P, if i<j then F i j else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    rw [sym j hj i hi]
  have negative : (∑ i ∈ P, ∑ j ∈ P, if i<j then -F i j else 0) =
      -(∑ i ∈ P, ∑ j ∈ P, if i<j then F i j else 0) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro j hj
    split_ifs <;> ring
  linarith only [e,symmetry,negative,quad]

theorem covariance_reciprocal_no_gain (S : Finset ι) (P : Finset ℕ)
    (μ : ι → ℝ) (X : ι → ℕ → ℝ) (U K M : ℝ)
    (pos : ∀ ω ∈ S, 0 ≤ μ ω) (mass : S.sum μ=1)
    (binary : ∀ ω ∈ S, ∀ i ∈ P, X ω i=0 ∨ X ω i=1)
    (up : 0 < U) (cut : ∀ i ∈ P, U ≤ (i:ℝ))
    (recip : (∑ i ∈ P, 1/(i:ℝ)) ≤ K) (mp : 0 ≤ M) :
    let w := fun i => ∑ ω ∈ S, μ ω*X ω i
    let v := fun i => w i*(1-w i)
    let γ := fun i j => ∑ ω ∈ S, μ ω*(X ω i-w i)*(X ω j-w j)
    M*(∑ i ∈ P, ∑ j ∈ P, if i<j then -γ i j/((i:ℝ)*(j:ℝ)) else 0) ≤
      M/2*(∑ i ∈ P, v i/(i:ℝ)^2) ∧
    M/2*(∑ i ∈ P, v i/(i:ℝ)^2) ≤ M*K/(8*U) := by
  intro w v γ
  let a := fun i : ℕ => 1/(i:ℝ)
  let F := fun i j => a i*a j*γ i j
  have diag (i : ℕ) (hi : i ∈ P) : γ i i = v i := by
    calc
      _ = ∑ ω ∈ S, ((μ ω*X ω i-2*w i*(μ ω*X ω i))+(w i)^2*μ ω) := by
        apply sum_congr rfl
        intro ω hω
        rcases binary ω hω i hi with z|z <;> rw [z] <;> ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,mass]
        change w i-2*w i*w i+(w i)^2*1 = w i*(1-w i)
        ring
  have sym (i : ℕ) (hi : i ∈ P) (j : ℕ) (hj : j ∈ P) : F i j=F j i := by
    have e : γ i j=γ j i := by
      apply sum_congr rfl
      intro ω hω
      ring
    dsimp [F]
    rw [e]
    ring
  have quad : 0 ≤ ∑ i ∈ P, ∑ j ∈ P, F i j :=
    finite_centered_quadratic S P μ X w a pos
  have pair := covariance_pair_budget P F sym quad
  have ip (i : ℕ) (hi : i ∈ P) : 0 < (i:ℝ) := up.trans_le (cut i hi)
  have dsum : (∑ i ∈ P, F i i) = ∑ i ∈ P, v i/(i:ℝ)^2 := by
    apply sum_congr rfl
    intro i hi
    dsimp [F,a]
    rw [diag i hi]
    rw [pow_two]
    field_simp [(ip i hi).ne'] <;> ring
  have psum : (∑ i ∈ P, ∑ j ∈ P, if i<j then -F i j else 0) =
      ∑ i ∈ P, ∑ j ∈ P, if i<j then -γ i j/((i:ℝ)*(j:ℝ)) else 0 := by
    apply sum_congr rfl
    intro i hi
    apply sum_congr rfl
    intro j hj
    split_ifs
    · dsimp [F,a]
      field_simp [(ip i hi).ne',(ip j hj).ne']
      <;> ring
    · rfl
  rw [dsum,psum] at pair
  constructor
  · have h := mul_le_mul_of_nonneg_left pair mp
    nlinarith only [h]
  · have term (i : ℕ) (hi : i ∈ P) : v i/(i:ℝ)^2 ≤ (1/(4*U))*(1/(i:ℝ)) := by
      have vb : v i ≤ 1/4 := by dsimp [v]; nlinarith [sq_nonneg (w i-1/2)]
      have h1 := div_le_div_of_nonneg_right vb (sq_nonneg (i:ℝ))
      have h2 : 1/(i:ℝ) ≤ 1/U :=
        (div_le_div_iff₀ (ip i hi) up).mpr (by simpa using cut i hi)
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 1/(i:ℝ) by positivity)
      calc
        _ ≤ (1/4)/((i:ℝ)^2) := h1
        _ = (1/4)*(1/(i:ℝ))*(1/(i:ℝ)) := by field_simp [(ip i hi).ne']; ring
        _ ≤ (1/4)*(1/U*(1/(i:ℝ))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = _ := by field_simp [up.ne',(ip i hi).ne']; ring
    have sBound : (∑ i ∈ P, v i/(i:ℝ)^2) ≤ K/(4*U) := by
      calc
        _ ≤ ∑ i ∈ P, (1/(4*U))*(1/(i:ℝ)) := sum_le_sum term
        _ = (1/(4*U))*(∑ i ∈ P, 1/(i:ℝ)) := by rw [mul_sum]
        _ ≤ (1/(4*U))*K := mul_le_mul_of_nonneg_left recip (by positivity)
        _ = _ := by ring
    have h := mul_le_mul_of_nonneg_left sBound (show 0 ≤ M/2 by positivity)
    calc
      _ ≤ M/2*(K/(4*U)) := h
      _ = _ := by rw [div_mul_div_comm]; congr 1 <;> ring

end Erdos708
