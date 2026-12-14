import Erdos708.BoundedShiftLoad
import Mathlib.Data.Nat.Log

namespace Erdos708
open Finset

/-- Ordered version of the residual long-lcm sum J in §7. Each unordered
pair is counted twice. Numerators are zero or one, proved below. -/
noncomputable def longCollisionMass {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (s : ℕ) (U : Finset Slot) : ℝ :=
  ∑ ij ∈ (compatiblePairs U (slotLabel slots)).filter
    (fun ij => M < (slotLabel slots ij.1).lcm (slotLabel slots ij.2)),
    ((exactList s M (slotLabel slots ij.1) ∩ exactList s M (slotLabel slots ij.2)).card : ℝ) /
      ((exactList s M (slotLabel slots ij.1)).card*(exactList s M (slotLabel slots ij.2)).card)

theorem long_collision_mass_nonneg {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (s : ℕ) (U : Finset Slot) :
    0 ≤ longCollisionMass slots s U := by
  unfold longCollisionMass
  exact sum_nonneg (fun _ _ => by positivity)

/-- Every long-lcm intersection is empty or a singleton. -/
theorem long_exact_intersection_card (s M h k : ℕ)
    (hp : 0<h) (kp : 0<k) (long : M<h.lcm k) :
    (exactList s M h ∩ exactList s M k).card ≤ 1 := by
  have inc : exactList s M h ∩ exactList s M k ⊆
      (window s M).filter (fun b => h∣b ∧ k∣b) := by
    intro b hb
    obtain ⟨hl,kl⟩ := mem_inter.mp hb
    obtain ⟨inI,hd⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨inI,hd.1,(mem_filter.mp kl).2.1⟩
  exact (card_le_card inc).trans (by
    simpa [Nat.div_eq_of_lt long] using count_common_multiples s M h k hp kp)

/-- The structural restriction in §7: every remaining long compatible
pair has an additional cofactor slot, not two main/final slots. -/
theorem long_pair_additional {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (i j : Slot)
    (hi : i.1∈A) (hj : j.1∈A) (bounds : ∀ a∈A,0<a ∧ a≤M)
    (mi : 2≤(slotLabel slots i).primeFactors.card)
    (mj : 2≤(slotLabel slots j).primeFactors.card)
    (rel : relevantLabels (slotLabel slots i) (slotLabel slots j))
    (long : M<(slotLabel slots i).lcm (slotLabel slots j)) :
    additionalSlot slots i ∨ additionalSlot slots j := by
  by_cases ai : additionalSlot slots i
  · exact Or.inl ai
  by_cases aj : additionalSlot slots j
  · exact Or.inr aj
  have pos (k : Slot) (hk : k.1∈A) : 0<slotLabel slots k :=
    Nat.pos_of_dvd_of_pos (slotLabel_unitary slots k hk (bounds k.1 hk).1).1
      (bounds k.1 hk).1
  have si := slots.eligible_atoms _ (main_slot_eligible slots i hi ai mi).1
  have sj := slots.eligible_atoms _ (main_slot_eligible slots j hj aj mj).1
  exact (not_lt_of_ge (atom_bounded_lcm_le (pos i hi) (pos j hj) si sj rel.2.2 rel.2.1) long).elim

set_option maxHeartbeats 900000 in
/-- Exact lower-growth criterion, using the actual retained slot family
from trimming and its true long-lcm collision sum. The repair cost of
the long part is bounded by log_2 M, not a divisor-count power. -/
theorem H_le_lower_growth_finite {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (s L B : ℕ)
    (bounds : ∀ a∈A,0<a ∧ a≤M)
    (mp : 0<M) (wp : 0<W) (lp : 0<L) (bp : 0<B)
    (cube : M^2≤L^3) (cofactor : M*A.card≤L*W)
    (space : 4*L*B^2≤M)
    (divisors : ∀ h : ℕ,0<h → h≤M → h.divisors.card≤B) :
    ∃ U ⊆ (A ×ˢ (univ : Finset Bool)).filter
        (fun i => 2≤(slotLabel slots i).primeFactors.card),
      (∀ h, (U.filter (fun i=>slotLabel slots i=h)).card≤(exactList s M h).card) ∧
      (H M A (window s M) : ℝ) ≤
        2*A.card + (8*(A.card:ℝ)*B^2*L/M +
          64*(A.card:ℝ)*B^3*((A.card:ℝ)/W+2*(W:ℝ)/M))*B +
          2*longCollisionMass slots s U * (Nat.log 2 M : ℝ) := by
  classical
  let S := A ×ˢ (univ : Finset Bool)
  let label := slotLabel slots
  let T := S.filter (fun i => 2≤(label i).primeFactors.card)
  obtain ⟨U,ut,fits,ratioLower,loss⟩ := mixed_slots_ready slots s L B bounds mp wp lp bp
    cube cofactor space divisors
  have us : U⊆S := ut.trans (filter_subset _ _)
  have diff : (S \ U).filter (fun i=>2≤(label i).primeFactors.card)=T\U := by
    ext i
    simp [T,and_left_comm,and_comm]
  have range (i : Slot) (hi : i∈S) : 0<label i ∧ label i≤M := by
    have row := (mem_product.mp hi).1
    have ap := (bounds i.1 row).1
    have d := (slotLabel_unitary slots i row ap).1
    exact ⟨Nat.pos_of_dvd_of_pos d ap,(Nat.le_of_dvd ap d).trans (bounds i.1 row).2⟩
  have db (i : Slot) (hi : i∈S) : (label i).divisors.card≤B :=
    divisors _ (range i hi).1 (range i hi).2
  let r := min B (Nat.log 2 M)
  have rank (i : Slot) (hi : i∈S) : (label i).primeFactors.card≤r := by
    have pow := pow_prime_support_le_divisor_count (label i) (range i hi).1
    have h := (pow.trans (db i hi))
    have lt : (label i).primeFactors.card < 2^(label i).primeFactors.card := Nat.lt_two_pow_self
    apply le_min (by omega)
    have d : (label i).divisors.card≤label i := by
      rw [← canonical_divisors_eq _ (range i hi).1]
      exact (card_filter_le _ _).trans_eq (by simp [window])
    exact Nat.le_log_of_pow_le (by decide) (pow.trans (d.trans (range i hi).2))
  let c : ℝ := 1/(2*(B:ℝ))
  have cp : 0<c := by dsimp [c]; positivity
  let n : ℝ := A.card
  have un : (U.card:ℝ)≤2*n := by
    dsimp [n]
    have h : U.card≤2*A.card := (card_le_card us).trans_eq (by simp [S,Nat.mul_comm])
    exact_mod_cast h
  let P := compatiblePairs U label
  let R := fun ij : Slot × Slot =>
    ((exactList s M (label ij.1) ∩ exactList s M (label ij.2)).card:ℝ) /
      ((exactList s M (label ij.1)).card*(exactList s M (label ij.2)).card)
  let G := fun ij : Slot × Slot => (2*((label ij.1).gcd (label ij.2):ℝ)/M)/c^2
  let J := longCollisionMass slots s U
  have jn : 0≤J := long_collision_mass_nonneg slots s U
  have term (ij : Slot × Slot) (hij : ij∈P) :
      R ij ≤ G ij + if M<(label ij.1).lcm (label ij.2) then R ij else 0 := by
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hij).1
    by_cases long : M<(label ij.1).lcm (label ij.2)
    · rw [if_pos long]
      exact le_add_of_nonneg_left (by dsimp [G]; positivity)
    · rw [if_neg long,add_zero]
      exact exactList_collision_short s M (label ij.1) (label ij.2) c mp
        (range _ (us hi)).1 (range _ (us hj)).1 cp (le_of_not_gt long)
        (by simpa [c,div_eq_mul_inv,mul_comm] using ratioLower _ hi)
        (by simpa [c,div_eq_mul_inv,mul_comm] using ratioLower _ hj)
  have gcd := ordered_gcd_budget slots bounds U us B
    (fun i hi=>(mem_filter.mp (ut hi)).2) (fun i hi=>db i (us hi))
  have gcdBound : (∑ ij∈P,((label ij.1).gcd (label ij.2):ℝ))≤
      2*(U.card:ℝ)*B*((M:ℝ)*n+2*(W:ℝ)^2)/W := by
    apply (le_div_iff₀ (by exact_mod_cast wp)).mpr
    rw [mul_comm _ (W:ℝ)]
    exact_mod_cast gcd
  have sumG : (∑ ij∈P,G ij)≤32*n*(B:ℝ)^3*(n/W+2*(W:ℝ)/M) := by
    have e : (∑ ij∈P,G ij) ≤
        (2*((2*(U.card:ℝ)*B*((M:ℝ)*n+2*(W:ℝ)^2))/W)/M)/c^2 := by
      simp only [G,div_eq_mul_inv,← sum_mul,← mul_sum]
      have e := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left gcdBound (by norm_num : (0:ℝ)≤2))
          (Nat.cast_nonneg M)) (sq_nonneg c)
      simpa only [div_eq_mul_inv] using e
    calc
      _ ≤ (2*((2*(2*n)*B*((M:ℝ)*n+2*(W:ℝ)^2))/W)/M)/c^2 := e.trans (by gcongr)
      _ = _ := by
        dsimp [c]
        have wn : (W:ℝ)≠0 := by positivity
        have mn : (M:ℝ)≠0 := by positivity
        have bn : (B:ℝ)≠0 := by positivity
        field_simp [wn,mn,bn]
        ring
  have coll : (∑ ij∈P,R ij)≤32*n*(B:ℝ)^3*(n/W+2*(W:ℝ)/M)+J := by
    have q := sum_le_sum term
    rw [sum_add_distrib,← sum_filter] at q
    exact q.trans (add_le_add_right sumG J)
  have main := H_le_exact_list_ratios slots s r bounds U us rank fits
  change (H M A (window s M):ℝ) ≤
    2*n + ((((S\U).filter (fun i=>2≤(label i).primeFactors.card)).card:ℝ)+
       2*∑ ij∈P,R ij)*r at main
  rw [diff] at main
  refine ⟨U,ut,fits,?_⟩
  apply main.trans
  have rn : (r:ℝ)≤B := by exact_mod_cast min_le_left B (Nat.log 2 M)
  have rl : (r:ℝ)≤Nat.log 2 M := by exact_mod_cast min_le_right B (Nat.log 2 M)
  calc
    _ ≤ 2*n + (8*n*(B:ℝ)^2*L/M +
          2*(32*n*B^3*(n/W+2*(W:ℝ)/M)+J))*r := by
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (add_le_add loss (mul_le_mul_of_nonneg_left coll (by norm_num))) (Nat.cast_nonneg _)) _
    _ = 2*n + (8*n*(B:ℝ)^2*L/M +64*n*B^3*(n/W+2*(W:ℝ)/M))*r+2*J*r := by ring
    _ ≤ _ := by
      apply add_le_add
      · exact add_le_add_left (mul_le_mul_of_nonneg_left rn (by positivity)) _
      · exact mul_le_mul_of_nonneg_left rl (by positivity)

end Erdos708
