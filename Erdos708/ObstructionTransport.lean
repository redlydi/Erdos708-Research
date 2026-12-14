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


/-- Exact two-sided rounding error for each quotient interval in §4. -/
private theorem obstruction_row_rounding (T d p : ℕ) (dp : 0 < d) (pp : 0 < p) :
    |((T/(p*d)-T/2/(p*d):ℕ):ℝ) - (T:ℝ)/(2*d)*(1/(p:ℝ))| ≤ 1 := by
  have qp := Nat.mul_pos pp dp
  have qr : (0:ℝ) < (p*d:ℕ) := by exact_mod_cast qp
  have q2p : 0 < 2*(p*d) := by positivity
  have q2r : (0:ℝ) < (2*(p*d):ℕ) := by exact_mod_cast q2p
  have cut : T/2/(p*d) ≤ T/(p*d) := Nat.div_le_div_right (Nat.div_le_self _ _)
  have lo : (T:ℝ)/(p*d:ℕ) < ((T/(p*d):ℕ):ℝ)+1 := by
    apply (div_lt_iff₀ qr).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul qp).mp (Nat.lt_succ_self (T/(p*d)))
  have hi : ((T/(p*d):ℕ):ℝ) ≤ (T:ℝ)/(p*d:ℕ) := by
    apply (le_div_iff₀ qr).mpr
    exact_mod_cast Nat.div_mul_le_self T (p*d)
  have eq : T/2/(p*d) = T/(2*(p*d)) := Nat.div_div_eq_div_mul _ _ _
  have lo2 : (T:ℝ)/(2*(p*d):ℕ) < ((T/2/(p*d):ℕ):ℝ)+1 := by
    rw [eq]
    apply (div_lt_iff₀ q2r).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul q2p).mp (Nat.lt_succ_self (T/(2*(p*d))))
  have hi2 : ((T/2/(p*d):ℕ):ℝ) ≤ (T:ℝ)/(2*(p*d):ℕ) := by
    rw [eq]
    apply (le_div_iff₀ q2r).mpr
    exact_mod_cast Nat.div_mul_le_self T (2*(p*d))
  have e : (T:ℝ)/(2*d)*(1/(p:ℝ)) =
      (T:ℝ)/(p*d:ℕ)-(T:ℝ)/(2*(p*d):ℕ) := by
    push_cast
    field_simp [pp.ne',dp.ne']
    <;> ring
  rw [Nat.cast_sub cut,e,abs_le]
  constructor <;> linarith only [lo,hi,lo2,hi2]

/-- The source size is the reciprocal prime mass times the common scale,
up to one row per prime, with no asymptotic assumptions. -/
theorem obstruction_source_rounding (P : Finset ℕ) (T d : ℕ)
    (dp : 0 < d) (prime : ∀ p ∈ P, p.Prime) (large : ∀ p ∈ P, T < p^2) :
    |((obstructionSource P T d).card:ℝ) -
      (T:ℝ)/(2*d)*(∑ p ∈ P, 1/(p:ℝ))| ≤ P.card := by
  rw [obstruction_source_card P T d dp prime large,Nat.cast_sum,mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ P, |((T/(p*d)-T/2/(p*d):ℕ):ℝ) -
        (T:ℝ)/(2*d)*(1/(p:ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P, (1:ℝ) := sum_le_sum fun p hp =>
      obstruction_row_rounding T d p dp (prime p hp).pos
    _ = _ := by simp

/-- Quantitative §4 transport inequality. The explicitly stated gap
ensures no truncation of the prime deficit; the remaining rounding cost
is at most one per prime. -/
theorem tau_le_obstruction_transport_rounding (P : Finset ℕ) (T d s : ℕ)
    (dp : 0 < d) (prime : ∀ p ∈ P, p.Prime) (large : ∀ p ∈ P, T < p^2)
    (gap : ∀ p ∈ P, (T:ℝ)/(2*d)*(∑ q ∈ P, 1/(q:ℝ)) + P.card + p ≤
      (T:ℝ)/(2*d)) :
    let A := insert 3 (obstructionSource P T d)
    let N := (obstructionSource P T d).card
    (tau A (window s (A.sup id)):ℝ) ≤
      (2-(∑ p ∈ P, 1/(p:ℝ)))*(N:ℝ) +
        (∑ p ∈ P, ((primesTo (T/(p*d))).card:ℝ)) + P.card + 1 := by
  classical
  intro A N
  have count : N = ∑ p ∈ P, (T/(p*d)-T/2/(p*d)) :=
    obstruction_source_card P T d dp prime large
  have upper : (N:ℝ) ≤ (T:ℝ)/(2*d)*(∑ p ∈ P, 1/(p:ℝ)) + P.card := by
    have h := (abs_le.mp (obstruction_source_rounding P T d dp prime large)).2
    change (N:ℝ) - _ ≤ _ at h
    linarith only [h]
  have point (p : ℕ) (hp : p ∈ P) :
      N/p ≤ T/(p*d)-T/2/(p*d) := by
    have pp : (0:ℝ) < p := by exact_mod_cast (prime p hp).pos
    have g := gap p hp
    have h : (N:ℝ)/p ≤ (T:ℝ)/(2*d)*(1/(p:ℝ))-1 := by
      apply (div_le_iff₀ pp).mpr
      have e : ((T:ℝ)/(2*d)*(1/(p:ℝ))-1)*p = (T:ℝ)/(2*d)-p := by
        field_simp [pp.ne']
        <;> ring
      rw [e]
      linarith only [g,upper]
    have l := (abs_le.mp (obstruction_row_rounding T d p dp (prime p hp).pos)).1
    have f : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p := by
      apply (le_div_iff₀ pp).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    exact_mod_cast (show ((N/p:ℕ):ℝ) ≤ ((T/(p*d)-T/2/(p*d):ℕ):ℝ) by
      linarith only [h,l,f])
  have savings (p : ℕ) (hp : p ∈ P) :
      (N:ℝ)*(1/(p:ℝ))-1 ≤ ((N/p:ℕ):ℝ) := by
    have pp : (0:ℝ) < p := by exact_mod_cast (prime p hp).pos
    have h : (N:ℝ)/p < ((N/p:ℕ):ℝ)+1 := by
      apply (div_lt_iff₀ pp).mpr
      exact_mod_cast (Nat.div_lt_iff_lt_mul (prime p hp).pos).mp (Nat.lt_succ_self (N/p))
    rw [mul_one_div]
    linarith only [h]
  have sum := sum_le_sum savings
  rw [sum_sub_distrib,← mul_sum] at sum
  simp only [sum_const, nsmul_eq_mul, mul_one] at sum
  have cost := tau_le_obstruction_transport P T d s dp prime large
  change tau A (window s (A.sup id)) ≤ N + _ + _ + 1 at cost
  have cr : (tau A (window s (A.sup id)):ℝ) ≤
      (N:ℝ) + (∑ p ∈ P, ((primesTo (T/(p*d))).card:ℝ)) +
      (∑ p ∈ P, ((T/(p*d)-T/2/(p*d)-N/p:ℕ):ℝ)) + 1 := by
    exact_mod_cast cost
  have eqsum : (∑ p ∈ P, ((T/(p*d)-T/2/(p*d)-N/p:ℕ):ℝ)) =
      (N:ℝ) - (∑ p ∈ P, ((N/p:ℕ):ℝ)) := by
    rw [show (N:ℝ) = ∑ p ∈ P, ((T/(p*d)-T/2/(p*d):ℕ):ℝ) by
      exact_mod_cast count,← sum_sub_distrib]
    exact sum_congr rfl fun p hp => Nat.cast_sub (point p hp)
  rw [eqsum] at cr
  nlinarith only [cr,sum]

end Erdos708
