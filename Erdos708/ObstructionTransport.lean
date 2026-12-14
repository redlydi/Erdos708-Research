import Erdos708.ProgressionCover
import Erdos708.IndependentObstruction

namespace Erdos708
open Finset

set_option maxHeartbeats 2000000 in
/-- The finite saving in Theorem 4 on the actual obstruction family.
The cofactor may be any positive integer, including the dyadic scale
of the report. The length is exactly the maximum of the family. -/
theorem tau_le_obstruction_transport (P : Finset ℕ) (T d s : ℕ)
    (dp : 0 < d) (prime : ∀ p ∈ P, p.Prime) (large : ∀ p ∈ P, T < p^2) :
    let A := insert 3 (obstructionSource P T d)
    let N := (obstructionSource P T d).card
    tau A (window s (A.sup id)) ≤ N + (∑ p ∈ P, (primesTo (T/(p*d))).card) +
      (∑ p ∈ P, (T/(p*d) - T/2/(p*d) - N/p)) + 1 := by
  classical
  intro A N
  let M := A.sup id
  let t := fun p => T/2/(p*d)
  let l := fun p => T/(p*d)-t p
  have endpt (p : ℕ) : t p+l p = T/(p*d) :=
    Nat.add_sub_of_le (Nat.div_le_div_right (Nat.div_le_self T 2))
  have win (p : ℕ) : window (t p) (l p) = Ioc (T/2/(p*d)) (T/(p*d)) := by
    unfold window
    rw [endpt]
  have repr : obstructionSource P T d =
      P.biUnion (fun p => (window (t p) (l p)).image (fun x => p*d*x)) := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨ip,ix⟩ := mem_sigma.mp hi
      exact mem_biUnion.mpr ⟨i.1,ip,mem_image.mpr ⟨i.2,by rwa [win],rfl⟩⟩
    · intro ha
      obtain ⟨p,hp,h⟩ := mem_biUnion.mp ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [win] at hx
      exact mem_image.mpr ⟨⟨p,x⟩,mem_sigma.mpr ⟨hp,hx⟩,rfl⟩
  have total : N = ∑ p ∈ P, l p := obstruction_source_card P T d dp prime large
  have upper (a : ℕ) (ha : a ∈ A) : a ≤ M := le_sup (f := id) ha
  have apart (p : ℕ) (hp : p ∈ P) (i : ℕ) (hi : i ∈ P) : t i+l i < p := by
    rw [endpt,Nat.div_lt_iff_lt_mul (Nat.mul_pos (prime i hi).pos dp)]
    have h : T < p*i := by
      rcases le_total p i with h|h
      · exact (large p hp).trans_le (by rw [pow_two]; exact Nat.mul_le_mul_left p h)
      · exact (large i hi).trans_le (by rw [pow_two]; exact Nat.mul_le_mul_right i h)
    exact h.trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right i dp))
  have cap : N ≤ M/d := by
    have h : obstructionSource P T d ⊆ (window 0 M).filter (d ∣ ·) := by
      intro a ha
      have hi := upper a (mem_insert_of_mem ha)
      obtain ⟨i,h,rfl⟩ := mem_image.mp ha
      obtain ⟨ip,ix⟩ := mem_sigma.mp h
      have xp := Nat.zero_lt_of_lt (mem_Ioc.mp ix).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos (Nat.mul_pos (prime _ ip).pos dp) xp,
        by simpa using hi⟩,dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩
    have eq := countLevel_window 0 M d dp
    simp only [Nat.zero_add,Nat.zero_div,Nat.sub_zero] at eq
    exact (card_le_card h).trans eq.le
  have budget : d*(∑ i ∈ P, l i) ≤ M := by
    rw [← total,mul_comm]
    exact (Nat.le_div_iff_mul_le dp).mp cap
  have result := tau_le_band_progression P t l d s M dp prime apart budget
    ⟨upper _ (mem_insert_self ..),fun i hi x hx => upper _ (mem_insert_of_mem
      (show i*d*x ∈ obstructionSource P T d by
        rw [repr]
        exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨x,hx,rfl⟩⟩))⟩
  simp only [← repr,← total,endpt] at result
  exact result

end Erdos708
