import Erdos708.ArithmeticMoments
import Erdos708.RemainingFiniteTransfer

namespace Erdos708
open Finset
noncomputable section

theorem joint_independent_laplace_product (P : Finset ℕ) (r w : ℕ → ℝ) (s : ℝ) :
    (∑ B ∈ P.powerset, (∏ p ∈ B, r p)*(∏ p ∈ P \ B, (1-r p))*
      Real.exp (-s*∑ p ∈ B, w p)) =
      ∏ p ∈ P, (r p*Real.exp (-s*w p)+(1-r p)) := by
  classical
  rw [prod_add]
  apply sum_congr rfl
  intro B _
  rw [mul_sum, Real.exp_sum, prod_mul_distrib]
  ring

theorem joint_independent_exponential_moment (P : Finset ℕ) (r w : ℕ → ℝ)
    (rp : ∀ p ∈ P, 0 ≤ r p ∧ r p ≤ 1)
    (wp : ∀ p ∈ P, w p ≤ 1) :
    (∑ B ∈ P.powerset, (∏ p ∈ B, r p)*(∏ p ∈ P \ B, (1-r p))*
      Real.exp (∑ p ∈ B, w p)) ≤ Real.exp ((Real.exp 1-1)*∑ p ∈ P, r p) := by
  classical
  have eq := joint_independent_laplace_product P r w (-1)
  simp only [neg_neg, one_mul] at eq
  rw [eq, mul_sum, Real.exp_sum]
  apply prod_le_prod
  · intro p hp
    exact add_nonneg (mul_nonneg (rp p hp).1 (Real.exp_pos _).le) (sub_nonneg.mpr (rp p hp).2)
  · intro p hp
    have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (wp p hp)) (rp p hp).1
    have h' : r p*Real.exp (w p)+(1-r p) ≤ (Real.exp 1-1)*r p+1 := by linarith
    exact h'.trans (Real.add_one_le_exp _)

theorem joint_hinge_exponential_tail (S : Finset ℕ) (m X : ℕ → ℝ) (d K C : ℝ)
    (mp : ∀ b ∈ S, 0 ≤ m b) (xp : ∀ b ∈ S, 0 ≤ X b)
    (dp : 0 ≤ d) (mom : (∑ b ∈ S, m b*Real.exp (X b)) ≤ C) :
    (∑ b ∈ S.filter (fun b => K ≤ X b), m b*max (X b-d) 0) ≤
      (2*Real.exp (-K/2))*C := by
  classical
  have point (b : ℕ) (hb : b ∈ S.filter (fun b => K ≤ X b)) :
      m b*max (X b-d) 0 ≤ (2*Real.exp (-K/2))*(m b*Real.exp (X b)) := by
    have bs := (mem_filter.mp hb).1
    have hx := (mem_filter.mp hb).2
    have a : max (X b-d) 0 ≤ X b := max_le (by linarith) (xp b bs)
    have ex : X b ≤ 2*Real.exp (X b/2) := by
      linarith [Real.add_one_le_exp (X b/2)]
    have e : Real.exp (X b/2) ≤ Real.exp (-K/2)*Real.exp (X b) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    have all := a.trans (ex.trans (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 2)))
    have paid := mul_le_mul_of_nonneg_left all (mp b bs)
    convert paid using 1 <;> ring
  have sub : (∑ b ∈ S.filter (fun b => K ≤ X b), m b*Real.exp (X b)) ≤
      ∑ b ∈ S, m b*Real.exp (X b) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun b hb _ => mul_nonneg (mp b hb) (Real.exp_pos _).le)
  calc
    _ ≤ ∑ b ∈ S.filter (fun b => K ≤ X b), (2*Real.exp (-K/2))*(m b*Real.exp (X b)) := sum_le_sum point
    _ = (2*Real.exp (-K/2))*(∑ b ∈ S.filter (fun b => K ≤ X b), m b*Real.exp (X b)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub.trans mom) (by positivity)

theorem slow_short_pair_coprime (p u v U N : ℕ)
    (pp : 0 < p) (uv : p*u*v ≤ N)
    (rough : u.gcd v ≠ 1 → U ≤ u.gcd v)
    (short : N < U*(p*u).lcm (p*v)) : u.gcd v = 1 := by
  by_contra h
  have a : (p*u).lcm (p*v) ∣ p*(u.lcm v) :=
    Nat.lcm_dvd (Nat.mul_dvd_mul_left p (Nat.dvd_lcm_left u v))
      (Nat.mul_dvd_mul_left p (Nat.dvd_lcm_right u v))
  have up : u ≠ 0 := by
    intro e
    simp [e] at short
  have vp : v ≠ 0 := by
    intro e
    simp [e] at short
  have b : (p*u).lcm (p*v) ≤ p*(u.lcm v) :=
    Nat.le_of_dvd (Nat.mul_pos pp (Nat.pos_of_ne_zero (Nat.lcm_ne_zero up vp))) a
  have c : U*(p*u).lcm (p*v) ≤ u.gcd v*(p*(u.lcm v)) :=
    Nat.mul_le_mul (rough h) b
  have eq : u.gcd v*(p*(u.lcm v)) = p*u*v := by
    calc
      _ = p*(u.gcd v*u.lcm v) := by ring
      _ = _ := by rw [Nat.gcd_mul_lcm]; ring
  exact (not_lt_of_ge (c.trans (eq.le.trans uv))) short

theorem slow_relative_forbidden_bank (R Q : Finset ℕ) (H V C e : ℝ)
    (lower : (1-e)*H*V ≤ (R.card:ℝ))
    (each : ∀ q ∈ Q, ((R.filter (q ∣ ·)).card:ℝ) ≤ C*H*V/(q:ℝ)) :
    (1-e-C*(∑ q ∈ Q, 1/(q:ℝ)))*H*V ≤
      ((R.filter (fun b => ∀ q ∈ Q, ¬ q ∣ b)).card:ℝ) := by
  classical
  let B := R.filter (fun b => ∃ q ∈ Q, q ∣ b)
  have split : (R.filter (fun b => ∀ q ∈ Q, ¬ q ∣ b)).card+B.card = R.card := by
    have h := filter_card_add_filter_neg_card_eq_card (s := R) (p := fun b => ∃ q ∈ Q, q ∣ b)
    simpa [B,not_exists,not_and,add_comm] using h
  have eq : B = Q.biUnion (fun q => R.filter (q ∣ ·)) := by
    ext b
    simp only [B,mem_filter,mem_biUnion]
    tauto
  have count := card_biUnion_le (s := Q) (t := fun q => R.filter (q ∣ ·))
  rw [← eq] at count
  have realcount : (B.card:ℝ) ≤ ∑ q ∈ Q, ((R.filter (q ∣ ·)).card:ℝ) := by exact_mod_cast count
  have all := realcount.trans (sum_le_sum each)
  have splitR : (((R.filter (fun b => ∀ q ∈ Q, ¬ q ∣ b)).card:ℝ))+(B.card:ℝ) = R.card := by exact_mod_cast split
  have norm : (∑ q ∈ Q, C*H*V/(q:ℝ)) = C*H*V*(∑ q ∈ Q, 1/(q:ℝ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro q _
    ring
  rw [norm] at all
  nlinarith only [lower,all,splitR]

end
end Erdos708
