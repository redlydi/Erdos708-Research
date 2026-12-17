import Erdos708.GroupAndBankBounds
import Erdos708.LowMomentCompletion

namespace Erdos708
open Finset

theorem central_prime_level_separation (A P : Finset ℕ) (s M c k : ℕ)
    (an : A.Nonempty) (pn : P.Nonempty) (kp : 0 < k)
    (bounds : ∀ a ∈ A, 2 ≤ a ∧ a ≤ M) (hc : c ∈ window s M)
    (prodCenter : (A.prod id) ∣ c)
    (pc : ∀ p ∈ P, p.Prime ∧ p ≤ M ∧ p ∣ c)
    (profile : ∀ p ∈ P, countLevel A p = k)
    (other : ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → p^j ≤ M →
      ¬ (p ∈ P ∧ j=1) → countLevel A (p^j) = 0)
    (close : ∀ b ∈ window s M, ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      b-c < p*q ∧ c-b < p*q) :
    tau A (window s M)=1 ∧ H M A (window s M)=1+P.card*(k-1) := by
  classical
  let I := window s M
  let V := fun p => I.filter (p ∣ ·)
  have pos (a : ℕ) (ha : a ∈ A) : 0 < a ∧ a ≤ M :=
    ⟨by have := (bounds a ha).1; omega,(bounds a ha).2⟩
  have all := whole_window_covers s pos
  have vs : ∀ p ∈ P, V p ⊆ I := fun p hp => filter_subset _ _
  have ce : ∀ p ∈ P, c ∈ V p := fun p hp => mem_filter.mpr ⟨hc,(pc p hp).2.2⟩
  have en : ∀ p ∈ P, k ≤ (V p).card := by
    intro p hp
    have z := all p (pc p hp).1 1 (by decide) (by simpa using (pc p hp).2.1)
    have z' : countLevel A p ≤ countLevel I p := by simpa only [pow_one] using z
    rw [profile p hp] at z'
    exact z'
  have dj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint ((V p).erase c) ((V q).erase c) := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro b hb hq'
    have pB := mem_filter.mp (mem_of_mem_erase hb)
    have qB := mem_filter.mp (mem_of_mem_erase hq')
    exact central_prime_bank_disjoint p q b c (pc p hp).1 (pc q hq).1 ne
      (pc p hp).2.2 (pc q hq).2.2 (mem_erase.mp hb).1
      (close b pB.1 p hp q hq ne) ⟨pB.2,qB.2⟩
  have eq (B : Finset ℕ) (sub : B ⊆ I) (p : ℕ) : (B ∩ V p).card = countLevel B p := by
    unfold countLevel
    congr 1
    ext b
    simp only [V,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  have equiv (B : Finset ℕ) (sub : B ⊆ I) :
      (∀ p ∈ P, k ≤ (B ∩ V p).card) ↔ Covers M A B := by
    constructor
    · intro h p pp j jp jm
      by_cases main : p ∈ P ∧ j=1
      · obtain ⟨hp,rfl⟩ := main
        simpa [profile p hp,eq B sub p] using h p hp
      · rw [other p pp j jp jm main]
        exact Nat.zero_le _
    · intro h p hp
      have z := h p (pc p hp).1 1 (by decide) (by simpa using (pc p hp).2.1)
      simpa [eq B sub p,profile p hp] using z
  constructor
  · have single : Admissible A {c} := by simpa [Admissible] using prodCenter
    have ex : (sizes I (Admissible A)).Nonempty :=
      ⟨1,{c},singleton_subset_iff.mpr hc,single,by simp⟩
    have upper : tau A I ≤ 1 := Nat.sInf_le ⟨{c},singleton_subset_iff.mpr hc,single,by simp⟩
    apply le_antisymm upper
    obtain ⟨B,sub,ad,card⟩ := Nat.sInf_mem ex
    change B.card = tau A I at card
    rw [← card]
    have bn : B.Nonempty := by
      by_contra hn
      have empty := Finset.not_nonempty_iff_eq_empty.mp hn
      obtain ⟨a,ha⟩ := an
      have d : a ∣ A.prod id := Finset.dvd_prod_of_mem id ha
      have one : a ∣ 1 := d.trans (by simpa [Admissible,empty] using ad)
      have a1 := Nat.dvd_one.mp one
      have h2 := (bounds a ha).1
      omega
    exact card_pos.mpr bn
  · have seteq : sizes I (Covers M A) =
      {n : ℕ | ∃ B ⊆ I, (∀ p ∈ P, k ≤ (B ∩ V p).card) ∧ B.card=n} := by
      ext n
      constructor
      · rintro ⟨B,sub,cov,card⟩
        exact ⟨B,sub,(equiv B sub).2 cov,card⟩
      · rintro ⟨B,sub,cov,card⟩
        exact ⟨B,sub,(equiv B sub).1 cov,card⟩
    change sInf (sizes I (Covers M A)) = _
    rw [seteq]
    exact central_bank_minimum P I c V k pn hc kp vs ce en dj

theorem local_collision_correction (S P : Finset ℕ) (hasPrime : ℕ → ℕ → Bool) :
    let m := fun p => ((S.filter (fun i => hasPrime i p = true)).card : ℝ)
    let R := P.filter (fun p => 0 < m p)
    (∑ p ∈ P, max (m p-1) 0)-((S.card:ℝ)-1) =
      (∑ p ∈ P, m p)-((S.card:ℝ)+R.card)+1 ∧
      (S.Nonempty → ∀ p ∈ P, (∀ i ∈ S, hasPrime i p = true) →
        (∀ q ∈ P, q ≠ p → m q ≤ 1) →
        (∑ q ∈ P, max (m q-1) 0)-((S.card:ℝ)-1)=0) := by
  intro m R
  constructor
  · have e := group_level_deficit S P hasPrime
    change (∑ p ∈ P, max (m p-1) 0) = (∑ p ∈ P, m p)-R.card at e
    linarith only [e]
  · intro sn p hp common other
    have mp : m p = S.card := by
      unfold m
      rw [filter_true_of_mem common]
    have sp : (1:ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr sn
    have sum : (∑ q ∈ P, max (m q-1) 0) = (S.card:ℝ)-1 := by
      rw [← insert_erase hp,sum_insert (not_mem_erase _ _)]
      have z : (∑ q ∈ P.erase p, max (m q-1) 0)=0 := by
        apply sum_eq_zero
        intro q hq
        exact max_eq_right (by have := other q (mem_of_mem_erase hq) (mem_erase.mp hq).1; linarith)
      rw [z,add_zero,mp,max_eq_left (by linarith)]
    linarith only [sum]

end Erdos708
