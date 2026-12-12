import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Int.ModEq
import Erdos708.BoundedShiftLoad

namespace Erdos708
open Finset Polynomial

/-- The arithmetic transfer in the shift certificate: if h divides the
certificate at s and at a target position s+i it divides the target
integer, then h divides the certificate at the small argument −i. -/
theorem dvd_eval_neg_of_dvd_shift (F : ℤ[X]) (s i h : ℕ)
    (cert : (h : ℤ) ∣ F.eval s) (hits : h ∣ s+i) :
    h ∣ (F.eval (-(i : ℤ))).natAbs := by
  have shift : (s : ℤ) ≡ -(i : ℤ) [ZMOD (h : ℤ)] := by
    apply Int.modEq_iff_dvd.mpr
    rw [show -(i : ℤ) - s = -((s : ℤ) + i) by ring, dvd_neg]
    exact_mod_cast hits
  have evalEq : F.eval s ≡ F.eval (-(i : ℤ)) [ZMOD (h : ℤ)] := by
    rw [F.eval_eq_sum_range, F.eval_eq_sum_range]
    let f := fun j => F.coeff j * (s : ℤ)^j
    let g := fun j => F.coeff j * (-(i : ℤ))^j
    change (∑ j ∈ _, f j) ≡ (∑ j ∈ _, g j) [ZMOD (h : ℤ)]
    generalize (range (F.natDegree + 1)) = R
    induction R using Finset.cons_induction with
    | empty => simp
    | cons j R mem ih =>
      rw [sum_cons, sum_cons]
      exact ((shift.pow j).mul_left (F.coeff j)).add ih
  have div : (h : ℤ) ∣ F.eval (-(i : ℤ)) :=
    Int.modEq_zero_iff_dvd.mp (evalEq.symm.trans cert.modEq_zero_int)
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr div

/-- Positions where the polynomial evaluates to zero are the exceptional
positions removed from the target window. Their number is at most its degree. -/
theorem polynomial_shift_roots_card (F : ℤ[X]) (nz : F ≠ 0) (s M : ℕ) :
    ((window s M).filter (fun b => F.eval (-((b-s : ℕ) : ℤ)) = 0)).card ≤ F.natDegree := by
  classical
  let V := (window s M).filter (fun b => F.eval (-((b-s : ℕ) : ℤ)) = 0)
  let f := fun b : ℕ => -((b-s : ℕ) : ℤ)
  have injective : Set.InjOn f (↑V : Set ℕ) := by
    intro b hb c hc eq
    have bp := (mem_Ioc.mp (mem_filter.mp hb).1).1
    have cp := (mem_Ioc.mp (mem_filter.mp hc).1).1
    have sub : b-s = c-s := by exact_mod_cast neg_injective eq
    omega
  have sub : (V.image f).val ⊆ F.roots := by
    intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (Finset.mem_val.mp hx)
    exact (Polynomial.mem_roots nz).mpr (mem_filter.mp hb).2
  calc
    _ = (V.image f).card := (card_image_of_injOn injective).symm
    _ ≤ _ := Polynomial.card_le_degree_of_subset_roots sub

private theorem natAbs_sum_bound {ι : Type*} (R : Finset ι) (f : ι → ℤ) :
    (∑ j ∈ R, f j).natAbs ≤ ∑ j ∈ R, (f j).natAbs := by
  induction R using Finset.cons_induction with
  | empty => simp
  | cons j R mem ih =>
    rw [sum_cons, sum_cons]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The integer certificate at a small argument has polynomial size
uniformly in the actual shift. -/
theorem polynomial_eval_neg_natAbs_le (F : ℤ[X]) (M D K i : ℕ)
    (mp : 0 < M) (ip : i ≤ M) (deg : F.natDegree ≤ D)
    (coeff : ∀ j, (F.coeff j).natAbs ≤ M^K) :
    (F.eval (-(i : ℤ))).natAbs ≤ (D+1)*M^(D+K) := by
  rw [F.eval_eq_sum_range' (n := D+1) (by omega)]
  refine (natAbs_sum_bound _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range (D+1), M^(D+K) := by
      apply sum_le_sum
      intro j hj
      have jD : j ≤ D := Nat.le_of_lt_succ (mem_range.mp hj)
      have p : i^j ≤ M^D := (Nat.pow_le_pow_left ip j).trans (Nat.pow_le_pow_right mp jD)
      have prod := Nat.mul_le_mul (coeff j) p
      simpa [Int.natAbs_mul, Int.natAbs_pow, pow_add, Nat.mul_comm] using prod
    _ = _ := by simp

/-- The exact representatives left after excluding positions at roots. -/
def certificateExactList (F : ℤ[X]) (s M h : ℕ) : Finset ℕ :=
  (exactList s M h).filter (fun b => F.eval (-((b-s : ℕ) : ℤ)) ≠ 0)

/-- Excluding the exceptional positions reduces any exact list by at
most the degree of the certificate. -/
theorem certificate_list_loss (F : ℤ[X]) (nz : F ≠ 0) (s M h : ℕ) :
    (exactList s M h).card ≤ (certificateExactList F s M h).card + F.natDegree := by
  let root := fun b : ℕ => F.eval (-((b-s : ℕ) : ℤ)) = 0
  have le : ((exactList s M h).filter root).card ≤ ((window s M).filter root).card :=
    card_le_card (filter_subset_filter _ (filter_subset _ _))
  have eq := filter_card_add_filter_neg_card_eq_card (s := exactList s M h) root
  change _ + (certificateExactList F s M h).card = _ at eq
  have bound := le.trans (polynomial_shift_roots_card F nz s M)
  omega

/-- The arithmetic list-size estimate pays for the exceptional roots
when the cutoff leaves enough space. -/
theorem certificate_list_lower (F : ℤ[X]) (nz : F ≠ 0) (s M h B D : ℕ)
    (hp : 0 < h) (bp : 0 < B) (deg : F.natDegree ≤ D)
    (divisors : h.divisors.card ≤ B) (large : 4*h*B*(B+D) ≤ M) :
    ((M : ℝ)/h)/(4*(B : ℝ)) ≤ (certificateExactList F s M h).card := by
  have d1 : 2*h*B^2 ≤ M := by
    calc
      _ = (2*h*B)*B := by ring
      _ ≤ (4*h*B)*(B+D) := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
        (Nat.le_add_right _ _)
      _ ≤ _ := large
  have d2 : 4*h*B*D ≤ M := by
    exact (show 4*h*B*D ≤ 4*h*B*(B+D) by nlinarith).trans large
  have lower := exactList_lower_of_divisor_bound s M h B hp bp divisors d1
  have lost := (certificate_list_loss F nz s M h).trans (Nat.add_le_add_left deg _)
  have lostR : ((exactList s M h).card : ℝ) ≤
      ((certificateExactList F s M h).card : ℝ) + D := by exact_mod_cast lost
  have Dbound : (D : ℝ) ≤ ((M : ℝ)/h)/(4*(B : ℝ)) := by
    rw [div_div]
    apply (le_div_iff₀ (by positivity)).mpr
    have d2R : 4*(h : ℝ)*B*D ≤ M := by exact_mod_cast d2
    convert d2R using 1; ring
  have rel : ((M : ℝ)/h)/(2*(B : ℝ)) = 2*(((M : ℝ)/h)/(4*(B : ℝ))) := by ring
  rw [rel] at lower
  linarith

/-- At most one extra overflow per excluded point, in addition to the
usual shift error for unitary representatives. -/
theorem certificate_list_overflow (A : Finset ℕ) (F : ℤ[X]) (nz : F ≠ 0)
    (s M h μ : ℕ) (hp : 0 < h) (source : A ⊆ window 0 M)
    (freq : μ ≤ unitaryFrequency A h) :
    μ - (certificateExactList F s M h).card ≤ 2^h.primeFactors.card + F.natDegree := by
  have shiftError := exactList_overflow A s M h μ hp source freq
  have rootError := certificate_list_loss F nz s M h
  omega

/-- At each retained point the load of additional labels is controlled
by the divisors of the small integer certificate for that position. -/
theorem certificate_additional_point_load {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (F : ℤ[X]) (s b : ℕ) (hb : b ∈ window s M)
    (cert : ∀ h, 0 < additionalFrequency slots U h → (h : ℤ) ∣ F.eval s)
    (c : ℝ) (mp : 0 < M) (wp : 0 < W) (cp : 0 < c)
    (lists : ∀ h, 0 < additionalFrequency slots U h → 0 < h →
      c*((M : ℝ)/h) ≤ (certificateExactList F s M h).card) :
    let V := b.divisors.filter (fun h => b ∈ certificateExactList F s M h ∧
      0 < additionalFrequency slots U h)
    let z := (F.eval (-((b-s : ℕ) : ℤ))).natAbs
    (∑ h ∈ V, (additionalFrequency slots U h : ℝ)/(certificateExactList F s M h).card) ≤
      (z.divisors.card : ℝ)*((A.card : ℝ)/(c*W)) := by
  dsimp only
  apply le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity))
    (additional_divisor_load slots U sub bounds _ (fun h => (certificateExactList F s M h).card)
      c mp wp cp lists)
  intro h hm
  obtain ⟨hbdiv,he,hf⟩ := mem_filter.mp hm
  have nz := (mem_filter.mp he).2
  have eq : s+(b-s) = b := by have := (mem_Ioc.mp hb).1; omega
  have hd : h ∣ s+(b-s) := by
    rw [eq]
    exact (Nat.mem_divisors.mp hbdiv).1
  exact Nat.mem_divisors.mpr
    ⟨dvd_eval_neg_of_dvd_shift F s (b-s) h (cert h hf) hd, by simpa using nz⟩

/-- Averaging over the first restricted exact list controls the sum
of its collision ratios with all additional slots. -/
theorem sum_certificate_additional_ratios {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (F : ℤ[X]) (s z D : ℕ)
    (cert : ∀ h, 0 < additionalFrequency slots U h → (h : ℤ) ∣ F.eval s)
    (c : ℝ) (mp : 0 < M) (wp : 0 < W) (cp : 0 < c)
    (lists : ∀ h, 0 < additionalFrequency slots U h → 0 < h →
      c*((M : ℝ)/h) ≤ (certificateExactList F s M h).card)
    (target : ∀ b ∈ certificateExactList F s M z,
      (F.eval (-((b-s : ℕ) : ℤ))).natAbs.divisors.card ≤ D) :
    let Y := certificateExactList F s M
    (∑ j ∈ U.filter (additionalSlot slots),
      (((Y z ∩ Y (slotLabel slots j)).card : ℝ) /
       ((Y z).card * (Y (slotLabel slots j)).card))) ≤
      (D : ℝ)*((A.card : ℝ)/(c*W)) := by
  dsimp only
  let Y := certificateExactList F s M
  let types := fun b : ℕ => b.divisors.filter (fun h => b ∈ Y h ∧ 0 < additionalFrequency slots U h)
  have windowMem b (hb : b ∈ Y z) : b ∈ window s M := (mem_filter.mp (mem_filter.mp hb).1).1
  refine sum_additional_supported_ratios slots U (Y z) Y types _ (by positivity) ?_ ?_
  · intro b hb h bh hf
    have bp := (Nat.zero_le s).trans_lt (mem_Ioc.mp (windowMem b hb)).1
    have hd := (mem_filter.mp (mem_filter.mp bh).1).2.1
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,bp.ne'⟩,bh,hf⟩
  · intro b hb
    exact (certificate_additional_point_load slots U sub bounds F s b (windowMem b hb)
      cert c mp wp cp lists).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast target b hb) (by positivity))

/-- The selected mixed slots with sufficient restricted list capacities
and a uniform bound on the number omitted. -/
theorem certificate_mixed_slots_ready {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W)
    (F : ℤ[X]) (nz : F ≠ 0) (s L B D : ℕ) (deg : F.natDegree ≤ D) (smallD : D ≤ B) (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (mp : 0 < M) (wp : 0 < W) (lp : 0 < L) (bp : 0 < B)
    (cube : M^2 ≤ L^3) (cofactor : M*A.card ≤ L*W)
    (space : 8*L*B^2 ≤ M)
    (divisors : ∀ h : ℕ, 0 < h → h ≤ M → h.divisors.card ≤ B) :
    let S := A ×ˢ (univ : Finset Bool)
    let label := slotLabel slots
    let T := S.filter (fun i => 2 ≤ (label i).primeFactors.card)
    ∃ U ⊆ T,
      (∀ h, (U.filter (fun i => label i = h)).card ≤ (certificateExactList F s M h).card) ∧
      (∀ i ∈ U, ((M : ℝ)/label i)/(4*(B : ℝ)) ≤ (certificateExactList F s M (label i)).card) ∧
      ((T \ U).card : ℝ) ≤ 32*(A.card : ℝ)*(B : ℝ)^2*L/M := by
  classical
  dsimp only
  let S := A ×ˢ (univ : Finset Bool)
  let label := slotLabel slots
  let T := S.filter (fun i => 2 ≤ (label i).primeFactors.card)
  have range (i : Slot) (hi : i ∈ S) : 0 < label i ∧ label i ≤ M := by
    have r := (mem_product.mp hi).1
    have ar := bounds i.1 r
    have d := (slotLabel_unitary slots i r ar.1).1
    exact ⟨Nat.pos_of_dvd_of_pos d ar.1,(Nat.le_of_dvd ar.1 d).trans ar.2⟩
  have divBound (i : Slot) (hi : i ∈ S) : (label i).divisors.card ≤ B :=
    divisors _ (range i hi).1 (range i hi).2
  have labelL (i : Slot) (hi : i ∈ T) : label i ≤ L :=
    mixed_slot_le slots i (mem_product.mp (mem_filter.mp hi).1).1
      (mem_filter.mp hi).2 L wp cube cofactor
  let q := 4*L*B
  let m := M/q
  have qp : 0 < q := by positivity
  have qM : q ≤ M := by
    apply le_trans _ space
    dsimp [q]
    have b1 : 1 ≤ B := bp
    nlinarith [Nat.mul_le_mul_right L (Nat.mul_le_mul_left B b1)]
  have mp' : 0 < m := Nat.div_pos qM qp
  have ratioLower (i : Slot) (hi : i ∈ T) :
      ((M : ℝ)/label i)/(4*(B : ℝ)) ≤ ((certificateExactList F s M (label i)).card : ℝ) := by
    have hs := (mem_filter.mp hi).1
    apply certificate_list_lower F nz s M (label i) B D (range i hs).1 bp deg (divBound i hs)
    have d : 4*label i*B*(B+D) ≤ 4*L*B*(B+B) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (labelL i hi)))
        (Nat.add_le_add_left smallD _)
    exact d.trans (by convert space using 1; ring)
  have mdiv : (m : ℝ) ≤ (M : ℝ)/q := by
    apply (le_div_iff₀ (by exact_mod_cast qp)).mpr
    exact_mod_cast Nat.div_mul_le_self M q
  have sufficient (i : Slot) (hi : i ∈ T) : (label i).divisors.card ≤ B ∧
      m ≤ (certificateExactList F s M (label i)).card := by
    have dl := divBound i (mem_filter.mp hi).1
    refine ⟨dl,?_⟩
    have b : (M : ℝ)/q ≤ ((M : ℝ)/label i)/(4*(B : ℝ)) := by
      rw [div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast
        (Nat.mul_pos (range i (mem_filter.mp hi).1).1 (Nat.mul_pos (by decide : 0 < 4) bp)))
      push_cast [q]
      have h := (show (label i : ℝ) ≤ L by exact_mod_cast labelL i hi)
      calc
        _ ≤ L*(4*(B : ℝ)) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring
    exact_mod_cast mdiv.trans (b.trans (ratioLower i hi))
  obtain ⟨U,ut,fits,overflow⟩ := trim_mixed_slots_from_capacities slots
    (fun h => (certificateExactList F s M h).card) (B+D) m (fun i hi => (sufficient i hi).2) (by
      intro h hh
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hh
      have mixed : 2 ≤ (label i).primeFactors.card := (mem_filter.mp hi).2
      have hs := (mem_filter.mp hi).1
      have nt : 1 < label i := by
        by_contra no
        have one : label i = 1 := by have := (range i hs).1; omega
        simp [one] at mixed
      have freq := slot_multiplicity_le_frequency slots bounds T (filter_subset _ _) (label i) nt
      have src : A ⊆ window 0 M := fun a ha =>
        mem_Ioc.mpr ⟨(bounds a ha).1,by simpa using (bounds a ha).2⟩
      exact (certificate_list_overflow A F nz s M (label i) _ (range i hs).1 src freq).trans
        (Nat.add_le_add ((pow_prime_support_le_divisor_count _ (range i hs).1).trans (divBound i hs)) deg))
  have qfloor : M ≤ 2*q*m := by
    have mod := Nat.mod_lt M qp
    have eq := Nat.mod_add_div M q
    change M % q + q*m = M at eq
    have low := Nat.le_mul_of_pos_right q mp'
    nlinarith
  have loss : (((T \ U).card : ℕ) : ℝ) ≤ 32*(A.card : ℝ)*(B : ℝ)^2*L/M := by
    have le : M*(T \ U).card ≤ 2*q*m*(T \ U).card :=
      Nat.mul_le_mul_right _ qfloor
    have up : 2*q*m*(T \ U).card ≤ 2*q*(2*(2*A.card*B)) := by
      rw [Nat.mul_assoc]
      have err : 2*A.card*(B+D) ≤ 2*(2*A.card*B) := by
        have h := Nat.mul_le_mul_left (2*A.card) (Nat.add_le_add_left smallD B)
        convert h using 1; ring
      exact Nat.mul_le_mul_left _ (overflow.trans err)
    apply (le_div_iff₀ (by exact_mod_cast mp)).mpr
    have fin := le.trans up
    have re : (M : ℝ)*(T \ U).card ≤ 2*(q : ℝ)*(2*(2*(A.card : ℝ)*B)) := by exact_mod_cast fin
    push_cast [q] at re
    convert re using 1 <;> ring
  exact ⟨U,ut,fits,fun i hi => ratioLower i (ut hi),loss⟩

set_option maxHeartbeats 800000 in
/-- Finite covering error with a certificate for every additional
mixed label in the chosen extraction. -/
theorem H_le_residue_certificate_finite {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (F : ℤ[X]) (nz : F ≠ 0) (s L B D C : ℕ)
    (deg : F.natDegree ≤ D) (smallD : D ≤ B)
    (cert : ∀ i ∈ A ×ˢ (univ : Finset Bool), additionalSlot slots i →
      2 ≤ (slotLabel slots i).primeFactors.card → (slotLabel slots i : ℤ) ∣ F.eval s)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (mp : 0 < M) (wp : 0 < W) (lp : 0 < L) (bp : 0 < B)
    (cube : M^2 ≤ L^3) (cofactor : M*A.card ≤ L*W)
    (space : 8*L*B^2 ≤ M)
    (divisors : ∀ h : ℕ, 0 < h → h ≤ M → h.divisors.card ≤ B)
    (target : ∀ b ∈ window s M, (F.eval (-((b-s : ℕ) : ℤ))).natAbs.divisors.card ≤ C) :
    let n : ℝ := A.card
    (H M A (window s M) : ℝ) ≤
      2*n + (32*n*(B : ℝ)^2*L/M +
        2*(128*n*B^3*(n/W + 2*W/M) + 16*n*(n/W)*B*C))*B := by
  classical
  dsimp only
  let S := A ×ˢ (univ : Finset Bool)
  let label := slotLabel slots
  let Y := certificateExactList F s M
  have valid (h : ℕ) : Y h ⊆ exactList s M h := filter_subset _ _
  let T := S.filter (fun i => 2 ≤ (label i).primeFactors.card)
  obtain ⟨U,ut,fits,ratioLower,loss⟩ := certificate_mixed_slots_ready slots F nz s L B D deg smallD bounds mp wp lp bp
    cube cofactor space divisors
  have us : U ⊆ S := ut.trans (filter_subset _ _)
  have diff : (S \ U).filter (fun i => 2 ≤ (label i).primeFactors.card) = T \ U := by
    ext i
    simp [T,and_left_comm,and_comm]
  have db (i : Slot) (hi : i ∈ S) : (label i).divisors.card ≤ B := by
    have row := (mem_product.mp hi).1
    have ap := (bounds i.1 row).1
    have d := (slotLabel_unitary slots i row ap).1
    exact divisors _ (Nat.pos_of_dvd_of_pos d ap) ((Nat.le_of_dvd ap d).trans (bounds i.1 row).2)
  have rank (i : Slot) (hi : i ∈ S) : (label i).primeFactors.card ≤ B := by
    have row := (mem_product.mp hi).1
    have ap := (bounds i.1 row).1
    have pos := Nat.pos_of_dvd_of_pos (slotLabel_unitary slots i row ap).1 ap
    have le := (pow_prime_support_le_divisor_count (label i) pos).trans (db i hi)
    have lt : (label i).primeFactors.card < 2 ^ (label i).primeFactors.card := Nat.lt_two_pow_self
    omega
  let c : ℝ := 1/(4*(B : ℝ))
  have cp : 0 < c := by dsimp [c]; positivity
  let n : ℝ := A.card
  have un : (U.card : ℝ) ≤ 2*n := by
    dsimp [n]
    have h : U.card ≤ 2*A.card := (card_le_card us).trans_eq (by simp [S,Nat.mul_comm])
    exact_mod_cast h
  have lower i (hi : i ∈ U) : c*((M : ℝ)/label i) ≤ (Y (label i)).card := by
    simpa [c,div_eq_mul_inv,mul_comm] using ratioLower i hi
  have witness h (hf : 0 < additionalFrequency slots U h) :
      ∃ i ∈ U, additionalSlot slots i ∧ label i = h := card_pos.mp hf |>.imp
        (fun i hi => mem_filter.mp hi)
  have rests h (hf : 0 < additionalFrequency slots U h) : (h : ℤ) ∣ F.eval s := by
    obtain ⟨i,hi,add,rfl⟩ := witness h hf
    exact cert i (us hi) add (mem_filter.mp (ut hi)).2
  have coll := supported_shift_collision_budget slots U us bounds s B
    ((C : ℝ)*(n/(c*W))) c mp wp cp
    (fun i hi => (mem_filter.mp (ut hi)).2) (fun i hi => db i (us hi)) Y valid lower (by
      intro i hi
      refine sum_certificate_additional_ratios slots U us bounds F s (label i) C rests c mp wp cp ?_ ?_
      · intro h hf _
        obtain ⟨j,hj,_,rfl⟩ := witness h hf
        exact lower j hj
      · exact fun b hb => target b (mem_filter.mp (valid _ hb)).1)
  have main := H_le_supported_list_ratios slots s B bounds Y valid U us rank fits
  let r := fun ij : Slot × Slot => (((Y (label ij.1) ∩ Y (label ij.2)).card : ℝ)
    / ((Y (label ij.1)).card*(Y (label ij.2)).card))
  change (H M A (window s M) : ℝ) ≤
    2*n + ((((S \ U).filter (fun i => 2 ≤ (label i).primeFactors.card)).card : ℝ) +
      2 * ∑ ij ∈ compatiblePairs U label, r ij)*B at main
  rw [diff] at main
  have sumRatio : (∑ ij ∈ compatiblePairs U label, r ij) ≤
      128*n*(B : ℝ)^3*(n/W + 2*W/M) + 16*n*(n/W)*B*C := by
    refine coll.trans ?_
    dsimp only
    calc
      _ ≤ (2*((2*(2*n)*B*((M : ℝ)*n+2*(W : ℝ)^2))/W)/M)/c^2 +
          2*(2*n)*((C : ℝ)*(n/(c*W))) := by gcongr
      _ = _ := by
        dsimp [c]
        have wn : (W : ℝ) ≠ 0 := by positivity
        have mn : (M : ℝ) ≠ 0 := by positivity
        have bn : (B : ℝ) ≠ 0 := by positivity
        field_simp [wn,mn,bn]
        ring
  exact main.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (add_le_add loss (mul_le_mul_of_nonneg_left sumRatio (by norm_num))) (Nat.cast_nonneg _)) _)

end Erdos708
