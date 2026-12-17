import Erdos708.Deficit

namespace Erdos708
open Finset

/-- Reserve one multiple of a₀, then repair each remaining prime separately
by nested levels (bounded-prime report §4; interval transport §2). -/
theorem one_reserved_bound {A : Finset ℕ} {M a₀ : ℕ} (s : ℕ) (mem : a₀ ∈ A)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    tau A (window s M) ≤ 1 + ∑ a ∈ A.erase a₀, a.primeFactors.card := by
  obtain ⟨pos, le⟩ := bounds a₀ mem
  let b := s/a₀*a₀ + a₀
  have inside : b ∈ window s M := by
    have := Nat.mod_add_div s a₀
    rw [Nat.mul_comm a₀] at this
    have := Nat.mod_lt s pos
    have := Nat.div_mul_le_self s a₀
    apply mem_Ioc.mpr
    dsimp [b]
    omega
  have ab : a₀ ∣ b := dvd_add (dvd_mul_left _ _) (dvd_refl _)
  let S := A.erase a₀
  have limit (p : ℕ) :
      (exponentsTo M p).sup (fun j => countLevel A (p^j) - countLevel {b} (p^j)) ≤
        countLevel S p := by
    apply Finset.sup_le
    intro j hj
    have jp : 0 < j := (mem_Icc.mp (mem_filter.mp hj).1).1
    have lower : countLevel S (p^j) ≤ countLevel S p :=
      card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,
        (dvd_pow_self p (Nat.ne_of_gt jp)).trans (mem_filter.mp hx).2⟩
    have pieces : countLevel A (p^j) =
        countLevel S (p^j) + (if p^j ∣ a₀ then 1 else 0) := by
      unfold countLevel
      nth_rw 1 [← insert_erase mem]
      by_cases h : p^j ∣ a₀ <;> simp [S, filter_insert, h, Nat.add_comm]
    rw [pieces]
    by_cases h : p^j ∣ a₀
    · have one : countLevel {b} (p^j) = 1 := by
        unfold countLevel
        rw [Finset.filter_true_of_mem (by simpa using h.trans ab), card_singleton]
      rw [if_pos h, one]
      omega
    · simp [h]
      omega
  have total : (∑ p ∈ primesTo M, countLevel S p) ≤ ∑ a ∈ S, a.primeFactors.card := by
    simp only [countLevel, card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro a ha
    rw [← card_filter]
    apply card_le_card
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2,
      (mem_filter.mp hp).2, (bounds a (mem_of_mem_erase ha)).1.ne'⟩
  have base := tau_le_deficit_cost (F := {b}) M s bounds (singleton_subset_iff.mpr inside)
  simp only [card_singleton] at base
  exact base.trans (Nat.add_le_add_left ((sum_le_sum (fun p _ => limit p)).trans total) 1)

/-- The two-prime-support case of the coefficient-two bound, with all shifts,
all positive exponents and the finite saving of one reserved point. -/
theorem two_prime_support {A : Finset ℕ} {M : ℕ} (s : ℕ) (ne : A.Nonempty)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (rank : ∀ a ∈ A, a.primeFactors.card ≤ 2) :
    tau A (window s M) ≤ 2*A.card-1 := by
  obtain ⟨a, ha⟩ := ne
  have bound := one_reserved_bound s ha bounds
  have count := sum_le_sum (s := A.erase a) (fun b hb => rank b (mem_of_mem_erase hb))
  simp [card_erase_of_mem ha] at count
  have pos := card_pos.mpr (show A.Nonempty from ⟨a,ha⟩)
  omega

end Erdos708
