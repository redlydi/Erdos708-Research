import Erdos708.FiniteCompensation

namespace Erdos708
open Finset

theorem anchored_hinge_supermodular (C D : Finset ℕ) (w : ℕ → ℝ) (d : ℝ)
    (p : ∀ i, 0 ≤ w i) :
    max (C.sum w-d) 0+max (D.sum w-d) 0 ≤
      max ((C ∪ D).sum w-d) 0+max ((C ∩ D).sum w-d) 0 := by
  have mono (A B : Finset ℕ) (h : A ⊆ B) :=
    sum_le_sum_of_subset_of_nonneg (f := w) h (fun i _ _ => p i)
  have e : (C ∪ D).sum w + (C ∩ D).sum w = C.sum w + D.sum w := sum_union_inter
  have a := mono C (C ∪ D) subset_union_left
  have b := mono D (C ∪ D) subset_union_right
  have c := mono (C ∩ D) C inter_subset_left
  have z := mono (C ∩ D) D inter_subset_right
  simp only [max_def]
  split_ifs <;> linarith

theorem anchored_ordered_hinges (J : Finset ℕ) (P : ℕ → Finset ℕ)
    (w : ℕ → ℝ) (d : ℝ) (dp : 0 ≤ d) (p : ∀ i, 0 ≤ w i) :
    (∑ j ∈ J, (max ((P j).sum w-d) 0 -
      max ((P j ∩ (J.filter (· < j)).biUnion P).sum w-d) 0)) ≤
      max ((J.biUnion P).sum w-d) 0 := by
  induction J using Finset.induction_on_max with
  | h0 => simp [max_eq_right (neg_nonpos.mpr dp)]
  | @step j J hj ih =>
    have nj : j ∉ J := fun h => lt_irrefl j (hj j h)
    have eq (i : ℕ) (hi : i ∈ J) :
        (insert j J).filter (· < i) = J.filter (· < i) := by
      rw [filter_insert,if_neg (not_lt.mpr (hj i hi).le)]
    have top : (insert j J).filter (· < j) = J := by
      rw [filter_insert,if_neg (lt_irrefl _),filter_true_of_mem hj]
    have un : (insert j J).biUnion P = P j ∪ J.biUnion P := by ext; simp
    rw [sum_insert nj,top,un]
    have rest : (∑ i ∈ J, (max ((P i).sum w-d) 0 -
        max ((P i ∩ ((insert j J).filter (· < i)).biUnion P).sum w-d) 0)) =
        ∑ i ∈ J, (max ((P i).sum w-d) 0 -
        max ((P i ∩ (J.filter (· < i)).biUnion P).sum w-d) 0) :=
      sum_congr rfl fun i hi => by rw [eq i hi]
    rw [rest]
    have h := anchored_hinge_supermodular (P j) (J.biUnion P) w d p
    linarith only [h,ih]

theorem anchored_layer_payment (J : Finset ℕ) (P : ℕ → Finset ℕ)
    (w : ℕ → ℝ) (d : ℝ) (dp : 0 ≤ d) (p : ∀ i, 0 ≤ w i)
    (G H : ℕ → ℝ)
    (up : ∀ j ∈ J, G j ≤ max ((P j).sum w-d) 0)
    (low : ∀ j ∈ J, max ((P j).sum w-d-1) 0 ≤ G j)
    (tax : ∀ j ∈ J, max ((P j ∩ (J.filter (· < j)).biUnion P).sum w-d) 0 ≤ H j) :
    (∑ j ∈ J, (G j-H j)) ≤ max ((J.biUnion P).sum w-d) 0 ∧
    (∑ j ∈ J, max ((P j).sum w-d-1) 0)-(∑ j ∈ J,H j) ≤
      ∑ j ∈ J, (G j-H j) := by
  constructor
  · refine le_trans (sum_le_sum fun j hj => sub_le_sub (up j hj) (tax j hj)) ?_
    exact anchored_ordered_hinges J P w d dp p
  · rw [sum_sub_distrib]
    exact sub_le_sub_right (sum_le_sum low) _

theorem anchored_fractional_layer_payment {ι : Type*} (T J : Finset ι)
    (θ : ι → ℝ) (active : ι → ι → ℝ) (L : ι → ℝ)
    (g tax : ι → ℝ) (U : ℝ)
    (nonneg : ∀ t ∈ T, 0 ≤ θ t) (mass : T.sum θ = 1)
    (upper : ∀ t ∈ T, g t ≤ U)
    (lower : ∀ t ∈ T, (∑ j ∈ J, active t j * L j)-tax t ≤ g t) :
    (∑ t ∈ T, θ t*g t) ≤ U ∧
    (∑ j ∈ J, (∑ t ∈ T, θ t*active t j)*L j) -
      (∑ t ∈ T, θ t*tax t) ≤ ∑ t ∈ T, θ t*g t := by
  constructor
  · calc
      _ ≤ ∑ t ∈ T, θ t*U := sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (upper t ht) (nonneg t ht)
      _ = U := by rw [← sum_mul,mass,one_mul]
  · have a := sum_le_sum (s := T) fun t ht =>
      mul_le_mul_of_nonneg_left (lower t ht) (nonneg t ht)
    have eq : (∑ t ∈ T, θ t*((∑ j ∈ J, active t j*L j)-tax t)) =
        (∑ j ∈ J, (∑ t ∈ T, θ t*active t j)*L j)-(∑ t ∈ T, θ t*tax t) := by
      simp only [mul_sub,sum_sub_distrib,mul_sum,sum_mul,mul_assoc]
      rw [sum_comm (s := T) (t := J)]
    rw [eq] at a
    exact a

theorem anchored_fractional_coefficient_bound (Δ : ℝ) (k : ℕ)
    (one : 1 ≤ Δ) (positive : 0 < k) :
    Δ*((3:ℝ)^k+1) ≤ (6*Δ)^k := by
  have p : 0 ≤ Δ := by linarith
  have h : (1:ℝ) ≤ 3^k := one_le_pow₀ (by norm_num)
  have a : Δ*(3^k+1) ≤ 2*Δ*3^k := by nlinarith [mul_nonneg p (sub_nonneg.mpr h)]
  have z : 2*Δ ≤ (2*Δ)^k := by
    simpa using pow_le_pow_right₀ (show (1:ℝ) ≤ 2*Δ by linarith) (show 1 ≤ k by omega)
  calc
    _ ≤ 2*Δ*3^k := a
    _ ≤ (2*Δ)^k*3^k := mul_le_mul_of_nonneg_right z (by positivity)
    _ = (6*Δ)^k := by rw [← mul_pow]; congr 1; ring

theorem anchored_quadratic_overlap_bound {ι : Type*} (T : Finset ι)
    (θ massOf : ι → ℝ) (δ K Δ : ℝ)
    (tp : ∀ t ∈ T, 0 ≤ θ t) (lp : ∀ t ∈ T, 0 ≤ massOf t)
    (cap : ∀ t ∈ T, massOf t ≤ δ) (dp : 0 ≤ δ)
    (mass : (∑ t ∈ T, θ t*massOf t) ≤ Δ*K) :
    (∑ t ∈ T, θ t*(massOf t)^2) ≤ δ*Δ*K := by
  calc
    _ ≤ ∑ t ∈ T, δ*(θ t*massOf t) := by
      apply sum_le_sum
      intro t ht
      nlinarith only [mul_le_mul_of_nonneg_left (cap t ht) (mul_nonneg (tp t ht) (lp t ht))]
    _ = δ*(∑ t ∈ T, θ t*massOf t) := by rw [mul_sum]
    _ ≤ δ*(Δ*K) := mul_le_mul_of_nonneg_left mass dp
    _ = _ := by ring

theorem anchored_tiny_block_obstruction {ι : Type*} (J : Finset ι)
    (α massOf L : ι → ℝ) (C a Δ K : ℝ)
    (cp : 0 ≤ C) (ap : 0 ≤ a)
    (pos : ∀ j ∈ J, 0 ≤ α j ∧ 0 ≤ massOf j)
    (small : ∀ j ∈ J, massOf j ≤ a)
    (localBound : ∀ j ∈ J, L j ≤ C*(massOf j)^3/6)
    (mass : (∑ j ∈ J, α j*massOf j) ≤ Δ*K) :
    (∑ j ∈ J, α j*L j) ≤ C*a^2*Δ*K/6 := by
  have bound (j : ι) (hj : j ∈ J) : α j*L j ≤ (C*a^2/6)*(α j*massOf j) := by
    obtain ⟨p,q⟩ := pos j hj
    have h := pow_le_pow_left₀ q (small j hj) 2
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ C*α j*massOf j/6 by positivity)
    have h'' := mul_le_mul_of_nonneg_left (localBound j hj) p
    nlinarith only [h',h'']
  calc
    _ ≤ ∑ j ∈ J, (C*a^2/6)*(α j*massOf j) := sum_le_sum bound
    _ = (C*a^2/6)*(∑ j ∈ J, α j*massOf j) := by rw [mul_sum]
    _ ≤ (C*a^2/6)*(Δ*K) := mul_le_mul_of_nonneg_left mass (by positivity)
    _ = _ := by ring

end Erdos708
