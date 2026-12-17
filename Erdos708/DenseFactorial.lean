import Erdos708.DenseSaturationMoments

namespace Erdos708
open Finset
noncomputable section

def falling : ℕ → ℝ → ℝ
  | 0, _ => 1
  | k+1, x => x * falling k (x-1)

def reciprocalMass (Q : Finset ℕ) := ∑ q ∈ Q, (1:ℝ)/q

def factorialAverage (M d : ℕ) (Q : Finset ℕ) (k : ℕ) :=
  (∑ b ∈ window 0 M, if d ∣ b then falling k (saturationLoad Q b) else 0)/(M:ℝ)

private theorem factorial_step (M d : ℕ) (Q : Finset ℕ) (k : ℕ)
    (cd : ∀ q ∈ Q, Nat.Coprime d q) :
    factorialAverage M d Q (k+1) =
      ∑ q ∈ Q, factorialAverage M (d*q) (Q.erase q) k := by
  have expand (b : ℕ) :
      (if d ∣ b then falling (k+1) (saturationLoad Q b) else 0) =
      ∑ q ∈ Q, if d*q ∣ b then falling k (saturationLoad (Q.erase q) b) else 0 := by
    rw [falling]
    by_cases h : d ∣ b
    · rw [if_pos h]
      conv_lhs => lhs; unfold saturationLoad
      rw [sum_mul]
      refine sum_congr rfl fun q hq => ?_
      by_cases qb : q ∣ b
      · have eq : saturationLoad Q b = 1 + saturationLoad (Q.erase q) b := by
          unfold saturationLoad
          rw [← add_sum_erase Q _ hq,if_pos qb]
        rw [if_pos qb,if_pos ((cd q hq).mul_dvd_of_dvd_of_dvd h qb),one_mul,eq,add_sub_cancel_left]
      · have no : ¬d*q ∣ b := fun dv => qb ((dvd_mul_left q d).trans dv)
        rw [if_neg qb,if_neg no,zero_mul]
    · rw [if_neg h]
      exact (sum_eq_zero fun q _ => if_neg fun dv => h ((dvd_mul_right d q).trans dv)).symm
  unfold factorialAverage
  simp_rw [expand]
  rw [sum_comm]
  simp only [div_eq_mul_inv,sum_mul]

/-- Ordered distinct tuples, with the floor error and the loss from
deleting a previously used modulus both explicit. d is a coprime prefix.
The case r = 0 gives the upper bound without a lower mass hypothesis. -/
theorem factorial_average_bounds (M d : ℕ) (Q : Finset ℕ) (k : ℕ)
    (mp : 0 < M) (dp : 0 < d) (pos : ∀ q ∈ Q, 0 < q)
    (cop : ∀ q ∈ Q, ∀ p ∈ Q, q ≠ p → Nat.Coprime q p)
    (cd : ∀ q ∈ Q, Nat.Coprime d q)
    (r δ : ℝ) (rp : 0 ≤ r) (del : 0 ≤ δ) (atom : ∀ q ∈ Q, (1:ℝ)/q ≤ δ)
    (room : r = 0 ∨ r+k*δ ≤ reciprocalMass Q) :
    r^k/(d:ℝ) - (Q.card:ℝ)^k/M ≤ factorialAverage M d Q k ∧
      factorialAverage M d Q k ≤ (reciprocalMass Q)^k/(d:ℝ) := by
  induction k generalizing d Q with
  | zero =>
    simp only [factorialAverage,falling,pow_zero,sum_boole]
    exact canonical_multiple_density M d mp dp
  | succ k ih =>
    rw [factorial_step M d Q k cd]
    have mass (S : Finset ℕ) : 0 ≤ reciprocalMass S := sum_nonneg fun _ _ => by positivity
    have decomp (q : ℕ) (hq : q ∈ Q) :
        reciprocalMass Q = 1/(q:ℝ) + reciprocalMass (Q.erase q) :=
      (add_sum_erase Q (fun i => (1:ℝ)/i) hq).symm
    have step (q : ℕ) (hq : q ∈ Q) :
        r^k/((d*q:ℕ):ℝ) - (Q.card:ℝ)^k/M ≤ factorialAverage M (d*q) (Q.erase q) k ∧
          factorialAverage M (d*q) (Q.erase q) k ≤ (reciprocalMass Q)^k/((d*q:ℕ):ℝ) := by
      have sub := erase_subset q Q
      have room' : r = 0 ∨ r+k*δ ≤ reciprocalMass (Q.erase q) := by
        rcases room with h|h
        · exact Or.inl h
        right
        rw [Nat.cast_succ,decomp q hq] at h
        linarith only [h,atom q hq]
      have pair := ih (d*q) (Q.erase q) (Nat.mul_pos dp (pos q hq))
        (fun p hp => pos p (sub hp)) (fun i hi j hj => cop i (sub hi) j (sub hj))
        (fun i hi => Nat.coprime_mul_iff_left.mpr ⟨cd i (sub hi),
          cop q hq i (sub hi) (Ne.symm (mem_erase.mp hi).1)⟩)
        (fun i hi => atom i (sub hi)) room'
      constructor
      · refine le_trans (sub_le_sub_left ?_ _) pair.1
        exact div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card sub)) _) (by positivity)
      · refine pair.2.trans (div_le_div_of_nonneg_right ?_ (by positivity))
        apply pow_le_pow_left₀ (mass (Q.erase q)) _ k
        rw [decomp q hq]
        exact le_add_of_nonneg_left (by positivity)
    have factor (u : ℝ) :
        (∑ q ∈ Q, u/((d*q:ℕ):ℝ)) = u/(d:ℝ)*reciprocalMass Q := by
      simp only [reciprocalMass,mul_sum,Nat.cast_mul]
      exact sum_congr rfl fun _ _ => by ring
    constructor
    · refine le_trans ?_ (sum_le_sum fun q hq => (step q hq).1)
      rw [sum_sub_distrib,factor,sum_const,nsmul_eq_mul,pow_succ,pow_succ]
      have le : r ≤ reciprocalMass Q := by
        rcases room with e|e
        · exact e.symm ▸ mass Q
        exact le_trans (le_add_of_nonneg_right (by positivity)) e
      have ineq := mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ r^k/(d:ℝ))
      simp only [div_eq_mul_inv] at ineq ⊢
      linarith only [ineq]
    · refine (sum_le_sum fun q hq => (step q hq).2).trans_eq ?_
      rw [factor,pow_succ]
      ring


theorem saturation_fourth_moment (M : ℕ) (Q : Finset ℕ) (mp : 0 < M)
    (pos : ∀ q ∈ Q, 0 < q) (cop : ∀ q ∈ Q, ∀ p ∈ Q, q ≠ p → Nat.Coprime q p) :
    let S := reciprocalMass Q
    (∑ b ∈ window 0 M, (saturationLoad Q b)^4)/(M:ℝ) ≤ S^4+6*S^3+7*S^2+S := by
  have atom (q : ℕ) (hq : q ∈ Q) : (1:ℝ)/q ≤ 1 :=
    one_div_le_one_div_of_le zero_lt_one (by exact_mod_cast pos q hq) |>.trans (by norm_num)
  have upper (k : ℕ) : (∑ b ∈ window 0 M, falling k (saturationLoad Q b))/(M:ℝ) ≤
      (reciprocalMass Q)^k := by
    simpa [factorialAverage] using (factorial_average_bounds M 1 Q k mp one_pos pos cop
      (fun q _ => Nat.coprime_one_left _) 0 1 le_rfl zero_le_one atom (Or.inl rfl)).2
  have eq (z : ℝ) : z^4 = falling 4 z + 6*falling 3 z + 7*falling 2 z + falling 1 z := by
    simp [falling]
    ring
  dsimp only
  simp_rw [eq (saturationLoad Q _)]
  simp only [sum_add_distrib,← mul_sum,add_div,mul_div_assoc]
  have a := upper 1
  rw [pow_one] at a
  exact add_le_add (add_le_add (add_le_add (upper 4)
    (mul_le_mul_of_nonneg_left (upper 3) (by norm_num : (0:ℝ) ≤ 6)))
    (mul_le_mul_of_nonneg_left (upper 2) (by norm_num : (0:ℝ) ≤ 7))) a

/-- The third factorial moment vanishes when the rigidity loss vanishes
and the reciprocal mass stays bounded. The estimate holds at every M. -/
theorem saturation_third_control (M : ℕ) (Q A : Finset ℕ) (mp : 0 < M)
    (pos : ∀ q ∈ Q, 0 < q) (cop : ∀ q ∈ Q, ∀ p ∈ Q, q ≠ p → Nat.Coprime q p) :
    let S := reciprocalMass Q
    (factorialAverage M 1 Q 3)^2 ≤ (S^4+6*S^3+7*S^2+S) *
      ((∑ b ∈ window 0 M, (saturationLoad Q b - if b ∈ A then 2 else 0)^2)/(M:ℝ)) := by
  let Z := saturationLoad Q
  let V := window 0 M
  let W := fun b => Z b - if b ∈ A then 2 else 0
  have pt (b : ℕ) : |falling 3 (Z b)| ≤ (Z b)^2 * |W b| := by
    have eq : Z b = ((Q.filter (· ∣ b)).card : ℝ) := by simp [Z,saturationLoad,sum_boole]
    by_cases h : 2 ≤ (Q.filter (· ∣ b)).card
    · have hz : 2 ≤ Z b := by rw [eq]; exact_mod_cast h
      have wb : Z b-2 ≤ |W b| := by
        refine le_trans ?_ (le_abs_self _)
        unfold W
        split <;> linarith
      have f : falling 3 (Z b) = Z b*(Z b-1)*(Z b-2) := by simp [falling]; ring
      rw [f,abs_of_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))]
      exact mul_le_mul (by nlinarith) wb (by linarith) (sq_nonneg _)
    · have low : (Q.filter (· ∣ b)).card = 0 ∨ (Q.filter (· ∣ b)).card = 1 := by omega
      rcases low with e|e <;> simp [eq,e,falling]
  have bd := (abs_sum_le_sum_abs (fun b => falling 3 (Z b)) V).trans
    (sum_le_sum fun b _ => pt b)
  have cs := sum_mul_sq_le_sq_mul_sq V (fun b => Z b ^ 2) (fun b => |W b|)
  have fv (z : ℝ) : (z^2)^2 = z^4 := by ring
  simp only [fv,sq_abs] at cs
  have hh := (pow_le_pow_left₀ (abs_nonneg _) bd 2).trans cs
  rw [sq_abs] at hh
  dsimp only
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (saturation_fourth_moment M Q mp pos cop)
    (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)))
  simp only [factorialAverage,one_dvd,if_true,div_pow,div_mul_div_comm,← pow_two]
  exact div_le_div_of_nonneg_right hh (sq_nonneg _)

end
end Erdos708
