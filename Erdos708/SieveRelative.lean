import Erdos708.WindowSieve

namespace Erdos708
open Finset Real

private theorem sieve_ratio (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime)
    (t : ℝ) (ht : 0 ≤ t) :
    sieveProd P t ≤ exp ((t+2)*reciprocalMass P) * sieveProd P (-1) := by
  unfold sieveProd reciprocalMass
  rw [mul_sum,exp_sum,← prod_mul_distrib]
  refine prod_le_prod (fun p _ => by positivity) fun p h => ?_
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (pr p h).two_le
  have pp : (0:ℝ) < p := by linarith
  have inv : (1:ℝ)/p ≤ 1/2 := by gcongr
  have base : 1 ≤ exp (2/p) * (1 + (-1:ℝ)/p) := by
    rw [neg_div,← sub_eq_add_neg]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp (2/p)) (by linarith))
    rw [show (2:ℝ)/p = 2*(1/p) by ring]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1/p by positivity) (sub_nonneg.mpr inv)]
  rw [show (t+2)*(1/(p:ℝ)) = t/p+2/p by ring,exp_add,mul_assoc]
  exact (show 1+t/p ≤ exp (t/p) by simpa [add_comm] using add_one_le_exp (t/p)).trans
    (le_mul_of_one_le_right (exp_pos _).le base)

private theorem inv_density (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) :
    1 ≤ exp (2*reciprocalMass P)*sieveProd P (-1) := by
  simpa [sieveProd] using sieve_ratio P pr 0 le_rfl

private theorem trunc (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (k : ℕ) (D : ℝ)
    (mass : reciprocalMass P ≤ 3*D) (depth : 100*D ≤ k) :
    sieveProd P 2 / 2^k ≤ exp (-38*D)*sieveProd P (-1) := by
  have v : 0 < sieveProd P (-1) := pos_of_mul_pos_right
    (zero_lt_one.trans_le (inv_density P pr)) (exp_pos _).le
  have low := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [log_div one_ne_zero (by norm_num),log_one] at low
  rw [div_le_iff₀ (by positivity)]
  refine (sieve_ratio P pr 2 (by norm_num)).trans ?_
  rw [mul_right_comm,← exp_log (by positivity : (0:ℝ)<2^k),← exp_add,log_pow]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith)
      (Nat.cast_nonneg (α := ℝ) k)])) v.le

/-- Relative form of the two-block window estimate. Take D = log log M
and T = log D. The rounding budget is checked independently of the shift. -/
theorem relative_window_sieve (s M d j k : ℕ) (Q P : Finset ℕ) (D T : ℝ)
    (dp : 0 < d) (pq : ∀ q ∈ Q, q.Prime) (pp : ∀ p ∈ P, p.Prime)
    (dis : Disjoint P Q) (dq : ∀ q ∈ Q, Nat.Coprime d q) (cd : ∀ p ∈ P, Nat.Coprime d p)
    (tp : 0 ≤ T) (td : T ≤ D) (mq : reciprocalMass Q ≤ 3*D) (mp : reciprocalMass P ≤ 3*T)
    (dj : 100*D ≤ j) (tk : 100*T ≤ k)
    (budget : ((Q.card:ℝ)+1)^j*((P.card:ℝ)+1)^k ≤ (M:ℝ)/d * exp (-40*D)) :
    |(countLevel (siftRows (siftRows (window s M) Q) P) d : ℝ) -
      M*sieveProd Q (-1)*sieveProd P (-1)/d| ≤
      3*exp (-26*T)*(M*sieveProd Q (-1)*sieveProd P (-1)/d) := by
  have q := inv_density Q pq
  have p := inv_density P pp
  have vq := pos_of_mul_pos_right (zero_lt_one.trans_le q) (exp_pos _).le
  have vp := pos_of_mul_pos_right (zero_lt_one.trans_le p) (exp_pos _).le
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  let V := sieveProd Q (-1) * sieveProd P (-1)
  have a : exp (-40*D) ≤ exp (-26*T)*V := by
    refine (le_mul_of_one_le_right (exp_pos (-40*D)).le
      (one_le_mul_of_one_le_of_one_le q p)).trans ?_
    rw [mul_mul_mul_comm (exp _) (sieveProd Q _),← exp_add,← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (mul_pos vq vp).le
  have b : (sieveProd Q 2 / 2^j)*sieveProd P 1 ≤ exp (-26*T)*V := by
    have np : 0 ≤ sieveProd P 1 := prod_nonneg fun i _ => by positivity
    refine (mul_le_mul (trunc Q pq j D mq dj) (sieve_ratio P pp 1 zero_le_one)
      np (by positivity)).trans ?_
    rw [mul_mul_mul_comm,← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (mul_pos vq vp).le
  have c : sieveProd Q (-1)*(sieveProd P 2 / 2^k) ≤ exp (-26*T)*V := by
    refine (mul_le_mul_of_nonneg_left (trunc P pp k T mp tk) vq.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (mul_pos vq vp).le
  refine (two_block_sieve s M d j k Q P 2 2 (by norm_num) (by norm_num) dp pq pp dis dq cd).trans ?_
  have z : 0 ≤ (M:ℝ)/d := by positivity
  have h := add_le_add (budget.trans (mul_le_mul_of_nonneg_left a z))
    (mul_le_mul_of_nonneg_left (add_le_add b c) z)
  unfold V at h
  convert h using 1 <;> ring

end Erdos708
