import Erdos708.Cover
import Mathlib.Data.Nat.Lattice
import Mathlib.Data.Real.Basic

namespace Erdos708
open Finset

def window (s M : ℕ) := Ioc s (s + M)

def sizes (I : Finset ℕ) (P : Finset ℕ → Prop) : Set ℕ :=
  {k | ∃ B ⊆ I, P B ∧ B.card = k}

noncomputable def tau (A I : Finset ℕ) := sInf (sizes I (Admissible A))
noncomputable def H (M : ℕ) (A I : Finset ℕ) := sInf (sizes I (Covers M A))

/-- The j-th source multiple of q can be translated by q times floor(s/q). -/
theorem whole_window_covers {A : Finset ℕ} {M : ℕ} (s : ℕ)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) : Covers M A (window s M) := by
  intro p hp j _ _
  let q := p ^ j
  have hq : 0 < q := pow_pos hp.pos _
  apply Finset.card_le_card_of_injOn (fun a => a + s / q * q)
  · intro a h
    obtain ⟨hm, hd⟩ := mem_filter.mp h
    obtain ⟨apos, aM⟩ := ha a hm
    have qa := Nat.le_of_dvd apos hd
    have rem := Nat.mod_lt s hq
    have divmod := Nat.mod_add_div s q
    have prodle := Nat.div_mul_le_self s q
    apply mem_filter.mpr
    constructor
    · apply mem_Ioc.mpr
      rw [Nat.mul_comm q] at divmod
      change q ≤ a at qa
      omega
    · exact dvd_add hd (dvd_mul_left q _)
  · intro a _ b _ eq
    exact Nat.add_right_cancel eq

theorem tau_le_H {A : Finset ℕ} {M : ℕ} (s : ℕ)
    (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    tau A (window s M) ≤ H M A (window s M) := by
  let I := window s M
  have existsCover : (sizes I (Covers M A)).Nonempty :=
    ⟨I.card, I, Finset.Subset.rfl, whole_window_covers s ha, rfl⟩
  obtain ⟨B, sub, cov, card⟩ := Nat.sInf_mem existsCover
  apply Nat.sInf_le
  refine ⟨B, sub, admissible_of_covers (fun a h => (ha a h).1.ne') ?_
    (fun a h => (ha a h).2) cov, card⟩
  intro b hb
  have h := (Finset.mem_Ioc.mp (sub hb)).1
  omega

/-- The full interval bound covers the range M ≤ 2n before the
strict positive-density saving is needed. -/
theorem H_le_window_length {A : Finset ℕ} {M : ℕ} (s : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) : H M A (window s M) ≤ M := by
  apply Nat.sInf_le
  exact ⟨window s M, Finset.Subset.rfl, whole_window_covers s bounds,
    by simp [window]⟩

/-- Uniform epsilon formulation of the open asymptotic upper bound. -/
def UniversalCoefficientTwo : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ),
    N ≤ A.card → M ∈ A → (∀ a ∈ A, 2 ≤ a ∧ a ≤ M) →
    (tau A (window s M) : ℝ) ≤ (2 + ε) * A.card

end Erdos708
