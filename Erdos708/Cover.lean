import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos708
open Finset
open scoped BigOperators

/-- Number of elements divisible by the level q. -/
def countLevel (S : Finset ℕ) (q : ℕ) : ℕ := (S.filter (q ∣ ·)).card

def Covers (M : ℕ) (A B : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → p ^ j ≤ M →
    countLevel A (p ^ j) ≤ countLevel B (p ^ j)

def Admissible (A B : Finset ℕ) : Prop := (∏ x ∈ A, x) ∣ (∏ x ∈ B, x)

/-- Sum the counts for a positive-valued indexed family. Distinct indices
can have the same value. -/
theorem sum_levels_map {ι : Type*} (S : Finset ι) (g : ι → ℕ) {p K : ℕ} (hp : p.Prime)
    (pos : ∀ x ∈ S, g x ≠ 0) (bound : ∀ x ∈ S, (g x).factorization p ≤ K) :
    (∏ x ∈ S, g x).factorization p =
      ∑ j ∈ Icc 1 K, (S.filter (fun x => p^j ∣ g x)).card := by
  rw [Nat.factorization_prod pos, Finsupp.finset_sum_apply]
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have layers : ((Icc 1 K).filter (fun j => p ^ j ∣ g x)) = Icc 1 ((g x).factorization p) := by
    ext j
    simp only [mem_filter, mem_Icc, hp.pow_dvd_iff_le_factorization (pos x hx)]
    have := bound x hx
    omega
  rw [← Finset.card_filter, layers]
  simp

theorem sum_levels (S : Finset ℕ) {p K : ℕ} (hp : p.Prime)
    (pos : ∀ x ∈ S, x ≠ 0) (bound : ∀ x ∈ S, x.factorization p ≤ K) :
    (∏ x ∈ S, x).factorization p = ∑ j ∈ Icc 1 K, countLevel S (p ^ j) := by
  exact sum_levels_map S id hp pos bound

/-- Covering just the positive prime-power levels up to M suffices. -/
theorem admissible_of_covers {M : ℕ} {A B : Finset ℕ}
    (ha : ∀ x ∈ A, x ≠ 0) (hb : ∀ x ∈ B, x ≠ 0)
    (hm : ∀ x ∈ A, x ≤ M) (h : Covers M A B) : Admissible A B := by
  apply (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr ha)
    (Finset.prod_ne_zero_iff.mpr hb)).mp
  intro p
  by_cases hp : p.Prime
  · let K := (A ∪ B).sup (fun x => x.factorization p)
    rw [sum_levels A hp ha (K := K) (fun x hx => Finset.le_sup (f := fun n : ℕ => n.factorization p) (mem_union_left B hx)),
        sum_levels B hp hb (K := K) (fun x hx => Finset.le_sup (f := fun n : ℕ => n.factorization p) (mem_union_right A hx))]
    apply Finset.sum_le_sum
    intro j hj
    by_cases small : p ^ j ≤ M
    · exact h p hp j (mem_Icc.mp hj).1 small
    · have empty : A.filter (p ^ j ∣ ·) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro x hx hd
        exact small ((Nat.le_of_dvd (Nat.pos_of_ne_zero (ha x hx)) hd).trans (hm x hx))
      simp [countLevel, empty]
  · simp [Nat.factorization_eq_zero_of_non_prime _ hp]

end Erdos708
