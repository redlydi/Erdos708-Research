import Erdos708.SignedMarginal
import Erdos708.GlobalGluing
import Mathlib.Data.Nat.Choose.Basic

namespace Erdos708
open Finset
noncomputable section

theorem signed_five_factor_binomial (n : ℕ) (h : 5 ≤ n) :
    n-1 + n.choose 3 ≤ 14*n.choose 5 := by
  have first : ∀ k : ℕ, 5 ≤ k → k-1 ≤ 4*k.choose 5 := by
    intro k
    induction k with
    | zero => omega
    | succ k ih =>
      intro hk
      by_cases e : k=4
      · subst k
        decide
      · have k5 : 5 ≤ k := by omega
        have p : 1 ≤ k.choose 4 := Nat.choose_pos (by omega)
        have prev := ih k5
        rw [show (Nat.succ k).choose 5 = k.choose 4 + k.choose 5 from
          Nat.choose_succ_succ k 4]
        omega
  have eq : n.choose 5 * 10 = n.choose 3 * (n-3).choose 2 := by
    simpa only [show (5:ℕ).choose 3 = 10 by decide,show (5:ℕ)-3 = 2 by decide]
      using (Nat.choose_mul (n := n) (k := 5) (s := 3) h (by decide))
  have p : 1 ≤ (n-3).choose 2 := Nat.choose_pos (by omega)
  have second : n.choose 3 ≤ 10*n.choose 5 := by
    calc
      n.choose 3 = n.choose 3*1 := by simp
      _ ≤ n.choose 3*((n-3).choose 2) := Nat.mul_le_mul_left _ p
      _ = 10*n.choose 5 := eq.symm.trans (Nat.mul_comm _ _)
  have prev := first n h
  omega

theorem signed_four_label_unpaid_total (a b : ℝ)
    (ap : 0 ≤ a) (au : a ≤ 1) (bp : 0 ≤ b) (bu : b ≤ 1) :
    min (a+b) 1 + min (1-a) (1-b) +
      max (max (1-a) (1-b)) (a*b) ≤ 2 := by
  have ab1 : a*b ≤ a := by nlinarith [mul_nonneg ap (sub_nonneg.mpr bu)]
  have ab2 : a*b ≤ b := by nlinarith [mul_nonneg bp (sub_nonneg.mpr au)]
  simp only [min_def,max_def]
  split_ifs <;> linarith

theorem signed_two_predecessor_unpaid (u v z : ℝ)
    (up : 0 ≤ u) (vp : 0 ≤ v) (zp : 0 < z) :
    z*min (u/z) 1*min (v/z) 1 ≤ min u v := by
  have fu : 0 ≤ min (u/z) 1 := le_min (div_nonneg up zp.le) zero_le_one
  have fv : 0 ≤ min (v/z) 1 := le_min (div_nonneg vp zp.le) zero_le_one
  have hu : z*min (u/z) 1 ≤ u := by
    calc
      _ ≤ z*(u/z) := mul_le_mul_of_nonneg_left (min_le_left _ _) zp.le
      _ = u := by field_simp
  have hv : z*min (v/z) 1 ≤ v := by
    calc
      _ ≤ z*(v/z) := mul_le_mul_of_nonneg_left (min_le_left _ _) zp.le
      _ = v := by field_simp
  apply le_min
  · exact (mul_le_mul_of_nonneg_left (min_le_right (v/z) 1) (mul_nonneg zp.le fu)).trans (by simpa using hu)
  · calc
      _ = (z*min (v/z) 1)*min (u/z) 1 := by ring
      _ ≤ (z*min (v/z) 1)*1 := mul_le_mul_of_nonneg_left (min_le_right _ _) (mul_nonneg zp.le fv)
      _ ≤ v := by simpa using hv

theorem signed_four_core_lift (d b v G : ℝ)
    (dp : 0 ≤ d) (du : d ≤ 1) (bp : 0 ≤ b)
    (h : max (v-2) 0 ≤ G) :
    max (b+d*v-1-d) 0 ≤ b+d*G := by
  have hg : 0 ≤ G := (le_max_right _ _).trans h
  have e := mul_le_mul_of_nonneg_left ((le_max_left (v-2) 0).trans h) dp
  exact max_le (by nlinarith only [e,du]) (add_nonneg bp (mul_nonneg dp hg))

theorem signed_six_label_negative :
    (Nat.choose 6 2 : ℤ)-(Nat.choose 6 3 : ℤ) = -5 ∧
    (Nat.choose 6 2 : ℤ)-(Nat.choose 6 3 : ℤ) < (6:ℤ)-2 := by
  decide +kernel

theorem diagonal_general_penalty (m v : ℝ) (hm : 3 ≤ m) :
    (2/(m*(m-1)))*(m-1+v)+(2-m*(2/(m*(m-1))))*v =
      2*v+2*(1-v)/m := by
  have mn : m ≠ 0 := by linarith
  have md : m-1 ≠ 0 := by linarith
  field_simp [mn,md]
  <;> ring

theorem diagonal_general_masses (m : ℝ) (hm : 3 ≤ m) :
    let a := 2/(m*(m-1))
    let b := 2-m*a
    0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ a+b-1 := by
  dsimp only
  have mp : 0 < m := by linarith
  have md : 0 < m-1 := by linarith
  have den : 0 < m*(m-1) := mul_pos mp md
  have a : 0 ≤ 2/(m*(m-1)) := div_nonneg (by norm_num) den.le
  have h : m*(2/(m*(m-1))) ≤ 1 := by
    rw [← mul_div_assoc,div_le_iff₀ den]
    nlinarith only [mul_nonneg mp.le (show 0 ≤ m-3 by linarith)]
  exact ⟨a,by linarith,by linarith⟩

theorem diagonal_general_moment_balance (m : ℝ) (hm : 3 ≤ m) :
    let a := 2/(m*(m-1))
    let b := 2-m*a
    a+b/m = 2/m ∧ a+b = 1+(a+b-1) := by
  dsimp only
  have mn : m ≠ 0 := by linarith
  have md : m-1 ≠ 0 := by linarith
  constructor
  · field_simp [mn,md]
    <;> ring
  · ring

theorem rooted_deficit_integrand (x b : ℝ) :
    x-1 ≤ x-b+max (b-1) 0 := by
  linarith [le_max_left (b-1) (0:ℝ)]

theorem rooted_hinge_endpoint_identity (x : ℝ) (hx : 1 ≤ x) :
    x*(1-1/x) = max (x-1) 0 ∧
    (2 ≤ x → (x-1)*(1-1/(x-1)) = max (x-2) 0) := by
  have xn : x ≠ 0 := by linarith
  constructor
  · rw [max_eq_left (by linarith : 0 ≤ x-1)]
    field_simp [xn]
    <;> ring
  · intro h
    have d : x-1 ≠ 0 := by linarith
    rw [max_eq_left (by linarith : 0 ≤ x-2)]
    field_simp [d]
    <;> ring

theorem logarithmic_exact_rank_indicator (N k : ℕ) :
    (N.choose k : ℤ)-(k+1 : ℤ)*(N.choose (k+1):ℤ) ≤
      (if N=k then 1 else 0) := by
  by_cases e : N=k
  · subst N
    simp [Nat.choose_self,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
  · rw [if_neg e]
    rcases lt_or_gt_of_ne e with h|h
    · rw [Nat.choose_eq_zero_of_lt h,Nat.choose_eq_zero_of_lt (h.trans (Nat.lt_succ_self k))]
      simp
    · have eq := Nat.choose_succ_right_eq N k
      have p : 1 ≤ N-k := by omega
      have le : N.choose k ≤ N.choose k*(N-k) := by
        simpa using Nat.mul_le_mul_left (N.choose k) p
      rw [← eq] at le
      have le' : (N.choose k : ℤ) ≤ (N.choose (k+1):ℤ)*(k+1:ℤ) := by exact_mod_cast le
      linarith

theorem hyperforest_pair_capacity (J : Finset ℕ) (P : ℕ → Finset ℕ)
    (a : ℕ → ℝ) (p q : ℕ) (ne : p ≠ q)
    (F : ∀ S : Finset ℕ, S.Nonempty →
      (∑ j ∈ J, a j*max (((S ∩ P j).card:ℝ)-1) 0) ≤ (S.card:ℝ)-1) :
    (∑ j ∈ J.filter (fun j => p ∈ P j ∧ q ∈ P j), a j) ≤ 1 := by
  classical
  have h := F {p,q} (by simp)
  have card : ({p,q}:Finset ℕ).card = 2 := by simp [ne]
  rw [card] at h
  norm_num at h
  rw [sum_filter]
  have eq (j : ℕ) :
      a j*max (((({p,q}:Finset ℕ) ∩ P j).card:ℝ)-1) 0 =
        if p ∈ P j ∧ q ∈ P j then a j else 0 := by
    by_cases hp : p ∈ P j <;> by_cases hq : q ∈ P j
    · have e : ({p,q}:Finset ℕ) ∩ P j = {p,q} := by ext x; simp; aesop
      rw [e,card]
      norm_num [hp,hq]
    · have e : ({p,q}:Finset ℕ) ∩ P j = {p} := by ext x; simp; aesop
      rw [e,card_singleton]
      simp [hp,hq]
    · have e : ({p,q}:Finset ℕ) ∩ P j = {q} := by ext x; simp; aesop
      rw [e,card_singleton]
      simp [hp,hq]
    · have e : ({p,q}:Finset ℕ) ∩ P j = ∅ := by ext x; simp; aesop
      rw [e,card_empty]
      simp [hp,hq]
  rw [sum_congr rfl (fun j _ => eq j)] at h
  exact h

end
end Erdos708
