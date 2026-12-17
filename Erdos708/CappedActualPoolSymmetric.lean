import Erdos708.CappedActualPoolMainTerm
import Erdos708.CappedActualPoolCounts
import Erdos708.CappedActualPoolCollision

namespace Erdos708
open Finset

theorem capped_prime_pool_symmetric_mass (P : Finset ℕ) (k : ℕ)
    (prime : ∀ p ∈ P, p.Prime) (r δ : ℝ) (rp : 0 ≤ r) (del : 0 ≤ δ)
    (atom : ∀ p ∈ P, (1:ℝ)/p ≤ δ) (room : r = 0 ∨ r+k*δ ≤ reciprocalMass P) :
    let S := (k.factorial:ℝ)*∑ D ∈ P.powersetCard k, (1:ℝ)/(D.prod id:ℕ)
    r^k ≤ S ∧ S ≤ (reciprocalMass P)^k := by
  classical
  intro S
  let V := ∑ D ∈ P.powersetCard k, (1:ℝ)/(D.prod id:ℕ)
  let E := (k.factorial:ℝ)*((P.powersetCard k).card:ℝ)
  let F := (P.card:ℝ)^k
  have E0 : 0 ≤ E := by dsimp [E]; positivity
  have F0 : 0 ≤ F := by dsimp [F]; positivity
  have bounds (M : ℕ) (mp : 0 < M) :
      r^k ≤ S+(F+E)/(M:ℝ) ∧ S ≤ (reciprocalMass P)^k+E/(M:ℝ) := by
    have mpR : (0:ℝ) < M := Nat.cast_pos.mpr mp
    have fac := factorial_average_bounds M 1 P k mp (by decide)
      (fun p hp => (prime p hp).pos)
      (fun p hp q hq h => (prime p hp).coprime_iff_not_dvd.mpr
        (fun dv => h ((Nat.prime_dvd_prime_iff_eq (prime p hp) (prime q hq)).mp dv)))
      (fun p _ => Nat.coprime_one_left p) r δ rp del atom room
    have hLoad (b : ℕ) : saturationLoad P b = ((P.filter (· ∣ b)).card:ℝ) := by
      unfold saturationLoad
      rw [sum_boole]
    have hEq : factorialAverage M 1 P k =
        (k.factorial:ℝ)*(∑ D ∈ P.powersetCard k, (countLevel (window 0 M) (D.prod id):ℝ))/(M:ℝ) := by
      unfold factorialAverage
      simp only [one_dvd,if_true,hLoad,capped_prime_pool_falling_choose,← mul_sum,
        capped_prime_pool_binomial_incidence P (window 0 M) k prime]
    rw [hEq] at fac
    simp only [Nat.cast_one,div_one] at fac
    let T := ∑ D ∈ P.powersetCard k, (countLevel (window 0 M) (D.prod id):ℝ)
    have err := abs_le.mp (capped_prime_pool_binomial_mainterm P 0 M k prime)
    change -((P.powersetCard k).card:ℝ) ≤ T-M*V ∧ T-M*V ≤ _ at err
    have lo : S-E/(M:ℝ) ≤ (k.factorial:ℝ)*T/M := by
      apply (le_div_iff₀ mpR).mpr
      have h := mul_le_mul_of_nonneg_left err.1 (Nat.cast_nonneg (k.factorial))
      have cancel : E/(M:ℝ)*(M:ℝ) = E := div_mul_cancel₀ _ mpR.ne'
      rw [sub_mul,cancel]
      dsimp [S,E]
      change _ ≤ (k.factorial:ℝ)*T
      dsimp [V] at h
      nlinarith only [h]
    have hi : (k.factorial:ℝ)*T/M ≤ S+E/(M:ℝ) := by
      apply (div_le_iff₀ mpR).mpr
      have h := mul_le_mul_of_nonneg_left err.2 (Nat.cast_nonneg (k.factorial))
      rw [add_mul,div_mul_cancel₀ _ mpR.ne']
      dsimp [S,E,V] at *
      nlinarith only [h]
    change r^k-F/(M:ℝ) ≤ (k.factorial:ℝ)*T/M ∧
      (k.factorial:ℝ)*T/M ≤ (reciprocalMass P)^k at fac
    rw [add_div]
    constructor <;> linarith only [fac.1,fac.2,lo,hi]
  constructor
  · apply not_lt.mp
    intro h
    obtain ⟨M,hM⟩ := exists_nat_gt ((F+E)/(r^k-S))
    have mpR : (0:ℝ) < M := (div_nonneg (add_nonneg F0 E0) (sub_pos.mpr h).le).trans_lt hM
    have err := (div_lt_iff₀ (sub_pos.mpr h)).mp hM
    have small : (F+E)/(M:ℝ) < r^k-S := (div_lt_iff₀ mpR).mpr (by simpa [mul_comm] using err)
    have b := (bounds M (Nat.cast_pos.mp mpR)).1
    linarith only [b,small]
  · apply not_lt.mp
    intro h
    obtain ⟨M,hM⟩ := exists_nat_gt (E/(S-(reciprocalMass P)^k))
    have mpR : (0:ℝ) < M := (div_nonneg E0 (sub_pos.mpr h).le).trans_lt hM
    have err := (div_lt_iff₀ (sub_pos.mpr h)).mp hM
    have small : E/(M:ℝ) < S-(reciprocalMass P)^k := (div_lt_iff₀ mpR).mpr (by simpa [mul_comm] using err)
    have b := (bounds M (Nat.cast_pos.mp mpR)).2
    linarith only [b,small]
theorem capped_prime_pool_exact_rank_mass_lower (P : Finset ℕ) (s M k : ℕ)
    (prime : ∀ p ∈ P, p.Prime) (r δ X : ℝ) (rp : 0 ≤ r) (del : 0 ≤ δ)
    (atom : ∀ p ∈ P, (1:ℝ)/p ≤ δ) (room : r = 0 ∨ r+k*δ ≤ reciprocalMass P)
    (hX : 0 ≤ X)
    (small : ∀ D ∈ P.powersetCard k, ((D.prod id:ℕ):ℝ) ≤ X)
    (small' : ∀ D ∈ P.powersetCard (k+1), ((D.prod id:ℕ):ℝ) ≤ X) :
    (M:ℝ)*r^k/(k.factorial:ℝ)-X-
      (k+1:ℝ)*((M:ℝ)*(reciprocalMass P)^(k+1)/((k+1).factorial:ℝ)+X)
    ≤ (((window s M).filter (fun b => (P.filter (· ∣ b)).card = k)).card:ℝ) := by
  let V (j : ℕ) := ∑ D ∈ P.powersetCard j, (1:ℝ)/(D.prod id:ℕ)
  let T (j : ℕ) := ∑ D ∈ P.powersetCard j, (countLevel (window s M) (D.prod id):ℝ)
  have f0 (j : ℕ) : (0:ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have b := (capped_prime_pool_symmetric_mass P k prime r δ rp del atom room).1
  change r^k ≤ (k.factorial:ℝ)*V k at b
  have b' := (capped_prime_pool_symmetric_mass P (k+1) prime 0 δ (le_refl 0)
    del atom (Or.inl rfl)).2
  change ((k+1).factorial:ℝ)*V (k+1) ≤ _ at b'
  have lo : (M:ℝ)*r^k/(k.factorial:ℝ)-X ≤ T k := by
    have err := (abs_le.mp (capped_prime_pool_binomial_mainterm P s M k prime)).1
    change -((P.powersetCard k).card:ℝ) ≤ T k-M*V k at err
    have h := capped_prime_pool_product_card_bound P k X hX prime small
    have bd : r^k/(k.factorial:ℝ) ≤ V k := (div_le_iff₀ (f0 k)).mpr (by simpa only [mul_comm] using b)
    have m := mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg (α := ℝ) M)
    rw [← mul_div_assoc] at m
    linarith only [err,h,m]
  have hi : T (k+1) ≤ (M:ℝ)*(reciprocalMass P)^(k+1)/((k+1).factorial:ℝ)+X := by
    have err := (abs_le.mp (capped_prime_pool_binomial_mainterm P s M (k+1) prime)).2
    change T (k+1)-M*V (k+1) ≤ ((P.powersetCard (k+1)).card:ℝ) at err
    have h := capped_prime_pool_product_card_bound P (k+1) X hX prime small'
    have bd : V (k+1) ≤ (reciprocalMass P)^(k+1)/((k+1).factorial:ℝ) := (le_div_iff₀ (f0 (k+1))).mpr (by simpa only [mul_comm] using b')
    have m := mul_le_mul_of_nonneg_left bd (Nat.cast_nonneg (α := ℝ) M)
    rw [← mul_div_assoc] at m
    linarith only [err,h,m]
  exact (sub_le_sub lo (mul_le_mul_of_nonneg_left hi (by positivity))).trans
    (capped_prime_pool_exact_rank_lower P (window s M) k prime)
end Erdos708
