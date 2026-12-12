import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Linarith

namespace Erdos708

private def balanced (u v : ℕ) := ∀ p : ℕ, p.Prime → p ∣ u → u ≤ v * p

private theorem extend_smaller {u v n q : ℕ} (order : u ≤ v) (qpos : 0 < q)
    (fac : n = (u*q)*v) (smallest : q = n.minFac) (old : balanced v u) :
    balanced (u*q) v ∧ balanced v (u*q) := by
  constructor
  · intro p prime divides
    have d : p ∣ n := fac ▸ divides.trans (dvd_mul_right _ _)
    exact Nat.mul_le_mul order (smallest ▸ Nat.minFac_le_of_dvd prime.two_le d)
  · intro p prime divides
    exact (old p prime divides).trans (Nat.mul_le_mul_right p (Nat.le_mul_of_pos_right _ qpos))

private theorem split_aux (n : ℕ) (pos : 0 < n) :
    ∃ u v : ℕ, n = u*v ∧ balanced u v ∧ balanced v u := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases one : n = 1
    · exact ⟨1,1,by omega,fun p hp _ => by simpa using hp.one_le,
        fun p hp _ => by simpa using hp.one_le⟩
    let q := n.minFac
    have hq : q.Prime := Nat.minFac_prime one
    have div := Nat.div_mul_cancel (Nat.minFac_dvd n)
    obtain ⟨u,v,uv,bu,bv⟩ := ih (n/q) (Nat.div_lt_self pos hq.one_lt)
      (Nat.div_pos (Nat.le_of_dvd pos (Nat.minFac_dvd n)) hq.pos)
    have fac : n = (u*v)*q := by rw [← uv]; exact div.symm
    rcases le_total u v with h | h
    · have eq : n = (u*q)*v := by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using fac
      exact ⟨_,_,eq,extend_smaller h hq.pos eq rfl bv⟩
    · have eq : n = (v*q)*u := by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using fac
      exact ⟨_,_,eq,extend_smaller h hq.pos eq rfl bu⟩

/-- Bounded-prime-factors report, Lemma 2. Multiplicities are unrestricted. -/
theorem prime_factor_split (a : ℕ) (ha : 2 ≤ a) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ a = u*v ∧
      ∀ h ∈ [u,v], ∀ p : ℕ, p.Prime → p ∣ h → h^2 ≤ a*p := by
  obtain ⟨u,v,eq,bu,bv⟩ := split_aux a (by omega)
  have pos : 0 < u*v := by omega
  have hu := Nat.pos_of_mul_pos_right pos
  have hv := Nat.pos_of_mul_pos_left pos
  refine ⟨u,v,hu,hv,eq,?_⟩
  intro h hm p hp hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · simpa [pow_two,eq,Nat.mul_assoc] using Nat.mul_le_mul_left h (bu p hp hd)
  · simpa [pow_two,eq,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using Nat.mul_le_mul_left h (bv p hp hd)

/-- Corollary 2.1, including coincident labels. -/
theorem conflicting_lcm_le {h k p M : ℕ} (hp : p.Prime) (dh : p ∣ h) (dk : p ∣ k)
    (bh : h^2 ≤ M*p) (bk : k^2 ≤ M*p) : h.lcm k ≤ M := by
  have prod : h*k ≤ M*p := by
    rcases le_total h k with le | le
    · exact (Nat.mul_le_mul_right k le).trans (by simpa [pow_two] using bk)
    · exact (Nat.mul_le_mul_left h le).trans (by simpa [pow_two] using bh)
  by_cases zero : h = 0
  · simp [zero]
  have pg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left k (Nat.pos_of_ne_zero zero)) (Nat.dvd_gcd dh dk)
  have bound := (Nat.mul_le_mul_right (h.lcm k) pg).trans ((Nat.gcd_mul_lcm h k).le.trans prod)
  exact (Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using bound) hp.pos)

/-- Corollary 2.2 in its equivalent integral form h³ ≤ M². -/
theorem composite_label_cube {h M : ℕ} (hh : 1 < h) (comp : ¬ h.Prime)
    (bound : ∀ p : ℕ, p.Prime → p ∣ h → h^2 ≤ M*p) : h^3 ≤ M^2 := by
  have b := bound h.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd h)
  have b2 := Nat.mul_le_mul b b
  have q2 := Nat.minFac_sq_le_self (by omega : 0 < h) comp
  refine Nat.le_of_mul_le_mul_right (c := h) ?_ (by omega)
  calc h^3*h = h^2*h^2 := by simp [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
       _ ≤ (M*h.minFac)*(M*h.minFac) := b2
       _ = M^2*h.minFac^2 := by simp [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
       _ ≤ M^2*h := Nat.mul_le_mul_left _ q2

open Finset

/-- F_k(y), for integral y, as in the bounded-prime-factors report. -/
def fewFactors (k y : ℕ) :=
  ((Icc 1 y).filter (fun a => a.primeFactorsList.length ≤ k)).card

/-- Lemma 4, counting both label positions even when they coincide. -/
theorem divisible_label_count (A : Finset ℕ) (M k t : ℕ) (u v : ℕ → ℕ)
    (ht : 1 < t) (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M ∧ a.primeFactorsList.length ≤ k)
    (split : ∀ a ∈ A, a = u a * v a) :
    (A.filter (fun a => t ∣ u a)).card + (A.filter (fun a => t ∣ v a)).card ≤
      2 * fewFactors (k-1) (M/t) := by
  let S := A.filter (t ∣ ·)
  have size : S.card ≤ fewFactors (k-1) (M/t) := by
    apply card_le_card_of_injOn (fun a => a/t)
    · intro a h
      obtain ⟨mem, dvd⟩ := mem_filter.mp h
      obtain ⟨pos, bound, factors⟩ := ha a mem
      have qpos := Nat.div_pos (Nat.le_of_dvd pos dvd) (by omega : 0 < t)
      have eq := Nat.div_mul_cancel dvd
      have perm := (Nat.perm_primeFactorsList_mul qpos.ne' (by omega : t ≠ 0)).length_eq
      rw [eq, List.length_append] at perm
      have nonempty : t.primeFactorsList ≠ [] := by
        intro e
        have := (Nat.primeFactorsList_eq_nil t).mp e
        omega
      have lt := List.length_pos_iff.mpr nonempty
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨qpos, Nat.div_le_div_right bound⟩, by omega⟩
    · intro a ha' b hb' eq
      have aa := Nat.div_mul_cancel (mem_filter.mp ha').2
      have bb := Nat.div_mul_cancel (mem_filter.mp hb').2
      change a/t = b/t at eq
      exact aa.symm.trans ((congrArg (· * t) eq).trans bb)
  have first : A.filter (fun a => t ∣ u a) ⊆ S := by
    intro a h
    obtain ⟨mem, dvd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem, split a mem ▸ dvd.trans (dvd_mul_right _ _)⟩
  have second : A.filter (fun a => t ∣ v a) ⊆ S := by
    intro a h
    obtain ⟨mem, dvd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem, split a mem ▸ dvd.trans (dvd_mul_left _ _)⟩
  have l := (card_le_card first).trans size
  have r := (card_le_card second).trans size
  omega

end Erdos708
