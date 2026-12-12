import Erdos708.GcdAssembly

namespace Erdos708
open Finset

/-- The maximum mixed-label size is bounded by the larger of the cube
bound for main/final labels and the quotient bound for additional labels. -/
theorem mixed_slot_le {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W)
    (i : Slot) (row : i.1 ∈ A) (mixed : 2 ≤ (slotLabel slots i).primeFactors.card)
    (L : ℕ) (wp : 0 < W) (cube : M^2 ≤ L^3) (cofactor : M*A.card ≤ L*W) :
    slotLabel slots i ≤ L := by
  by_cases add : additionalSlot slots i
  · obtain ⟨flag,nextra⟩ := add
    cases hm : slots.main i.1 with
    | none => exact (nextra hm).elim
    | some d =>
      have facts := slots.extracted i.1 row d hm
      apply Nat.le_of_mul_le_mul_right (c := W) _ wp
      simpa [slotLabel, flag,facts.2.1] using facts.2.2.2.2.trans cofactor
  · exact (Nat.pow_le_pow_iff_left (by decide : (3 : ℕ) ≠ 0)).mp
      ((main_slot_eligible slots i row add mixed).2.trans cube)

/-- Select the mixed slots that fit their exact lists and bound the number
of omitted mixed slots. This trimming applies in both shift regimes. -/
theorem mixed_slots_ready {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W)
    (s L B : ℕ) (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (mp : 0 < M) (wp : 0 < W) (lp : 0 < L) (bp : 0 < B)
    (cube : M^2 ≤ L^3) (cofactor : M*A.card ≤ L*W)
    (space : 4*L*B^2 ≤ M)
    (divisors : ∀ h : ℕ, 0 < h → h ≤ M → h.divisors.card ≤ B) :
    let S := A ×ˢ (univ : Finset Bool)
    let label := slotLabel slots
    let T := S.filter (fun i => 2 ≤ (label i).primeFactors.card)
    ∃ U ⊆ T,
      (∀ h, (U.filter (fun i => label i = h)).card ≤ (exactList s M h).card) ∧
      (∀ i ∈ U, ((M : ℝ)/label i)/(2*(B : ℝ)) ≤ (exactList s M (label i)).card) ∧
      ((T \ U).card : ℝ) ≤ 8*(A.card : ℝ)*(B : ℝ)^2*L/M := by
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
  let q := 2*L*B
  let m := M/q
  have qp : 0 < q := by positivity
  have qM : q ≤ M := by
    apply le_trans _ space
    dsimp [q]
    have b1 : 1 ≤ B := bp
    nlinarith [Nat.mul_le_mul_right L (Nat.mul_le_mul_left B b1)]
  have mp' : 0 < m := Nat.div_pos qM qp
  have ratioLower (i : Slot) (hi : i ∈ T) :
      ((M : ℝ)/label i)/(2*(B : ℝ)) ≤ ((exactList s M (label i)).card : ℝ) := by
    have hs := (mem_filter.mp hi).1
    apply exactList_lower_of_divisor_bound s M (label i) B (range i hs).1 bp (divBound i hs)
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (labelL i hi))).trans
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right L (show 2 ≤ 4 by decide))).trans space)
  have mdiv : (m : ℝ) ≤ (M : ℝ)/q := by
    apply (le_div_iff₀ (by exact_mod_cast qp)).mpr
    exact_mod_cast Nat.div_mul_le_self M q
  have sufficient (i : Slot) (hi : i ∈ T) : (label i).divisors.card ≤ B ∧
      m ≤ (exactList s M (label i)).card := by
    have dl := divBound i (mem_filter.mp hi).1
    refine ⟨dl,?_⟩
    have b : (M : ℝ)/q ≤ ((M : ℝ)/label i)/(2*(B : ℝ)) := by
      rw [div_div]
      apply div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast
        (Nat.mul_pos (range i (mem_filter.mp hi).1).1 (Nat.mul_pos (by decide : 0 < 2) bp)))
      push_cast [q]
      have h := (show (label i : ℝ) ≤ L by exact_mod_cast labelL i hi)
      calc
        _ ≤ L*(2*(B : ℝ)) := mul_le_mul_of_nonneg_right h (by positivity)
        _ = _ := by ring
    exact_mod_cast mdiv.trans (b.trans (ratioLower i hi))
  obtain ⟨U,ut,fits,overflow⟩ := trim_mixed_slots slots bounds s B m sufficient
  have qfloor : M ≤ 2*q*m := by
    have mod := Nat.mod_lt M qp
    have eq := Nat.mod_add_div M q
    change M % q + q*m = M at eq
    have low := Nat.le_mul_of_pos_right q mp'
    nlinarith
  have loss : (((T \ U).card : ℕ) : ℝ) ≤ 8*(A.card : ℝ)*(B : ℝ)^2*L/M := by
    have le : M*(T \ U).card ≤ 2*q*m*(T \ U).card :=
      Nat.mul_le_mul_right _ qfloor
    have up : 2*q*m*(T \ U).card ≤ 2*q*(2*A.card*B) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ overflow
    apply (le_div_iff₀ (by exact_mod_cast mp)).mpr
    have fin := le.trans up
    have re : (M : ℝ)*(T \ U).card ≤ 2*(q : ℝ)*(2*(A.card : ℝ)*B) := by exact_mod_cast fin
    push_cast [q] at re
    convert re using 1 <;> ring
  exact ⟨U,ut,fits,fun i hi => ratioLower i (ut hi),loss⟩

set_option maxHeartbeats 600000 in
/-- Finite error bound prior to choosing powers of n and M.
The uniform divisor bound B is used for list losses, gcd budgets, and
the repair charge per omitted mixed slot. -/
theorem H_le_largeM_finite (A : Finset ℕ) (s M W L B : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (mp : 0 < M) (wp : 0 < W) (lp : 0 < L) (bp : 0 < B)
    (cube : M^2 ≤ L^3) (cofactor : M*A.card ≤ L*W)
    (space : 4*L*B^2 ≤ M)
    (divisors : ∀ h : ℕ, 0 < h → h ≤ M → h.divisors.card ≤ B) :
    let n : ℝ := A.card
    let E := 4*(B : ℝ)^2 *
      (4*n*B*(n/W + 2*W/M) + (2*n)^2*(L : ℝ)^2/(M : ℝ)^2)
    (H M A (window s M) : ℝ) ≤
      2*n + (8*n*(B : ℝ)^2*L/M + 2*E)*B := by
  classical
  dsimp only
  obtain ⟨slots⟩ := extracted_slots_exists A M W wp bounds
  let S := A ×ˢ (univ : Finset Bool)
  let label := slotLabel slots
  let T := S.filter (fun i => 2 ≤ (label i).primeFactors.card)
  have sizeS : S.card = 2*A.card := by simp [S,Nat.mul_comm]
  have range (i : Slot) (hi : i ∈ S) : 0 < label i ∧ label i ≤ M := by
    have r := (mem_product.mp hi).1
    have ar := bounds i.1 r
    have d := (slotLabel_unitary slots i r ar.1).1
    exact ⟨Nat.pos_of_dvd_of_pos d ar.1,(Nat.le_of_dvd ar.1 d).trans ar.2⟩
  have divBound (i : Slot) (hi : i ∈ S) : (label i).divisors.card ≤ B :=
    divisors _ (range i hi).1 (range i hi).2
  have rank (i : Slot) (hi : i ∈ S) : (label i).primeFactors.card ≤ B := by
    have d := (pow_prime_support_le_divisor_count (label i) (range i hi).1).trans (divBound i hi)
    have lt : (label i).primeFactors.card < 2 ^ (label i).primeFactors.card := Nat.lt_two_pow_self
    omega
  have labelL (i : Slot) (hi : i ∈ T) : label i ≤ L :=
    mixed_slot_le slots i (mem_product.mp (mem_filter.mp hi).1).1
      (mem_filter.mp hi).2 L wp cube cofactor
  obtain ⟨U,ut,fits,ratioLower,loss⟩ := mixed_slots_ready slots s L B bounds mp wp lp bp
    cube cofactor space divisors
  have us : U ⊆ S := ut.trans (filter_subset _ _)
  have diff : (S \ U).filter (fun i => 2 ≤ (label i).primeFactors.card) = T \ U := by
    ext i
    simp [T, and_left_comm, and_comm]
  let P := compatiblePairs U label
  let gcdWeight := fun ij : Slot × Slot => (label ij.1).gcd (label ij.2)
  let n : ℝ := A.card
  let G := 4*n*B*((M : ℝ)*n+2*(W : ℝ)^2)/W
  have countU : U.card ≤ 2*A.card := sizeS ▸ card_le_card us
  have gcdBudget : (∑ ij ∈ P, (gcdWeight ij : ℝ)) ≤ G := by
    have gcd := ordered_gcd_budget slots bounds U us B (fun i hi => (mem_filter.mp (ut hi)).2)
      (fun i hi => divBound i (us hi))
    -- Multiply the U.card bound by the nonnegative factors.
    apply (le_div_iff₀ (by exact_mod_cast wp)).mpr
    have f : W*(∑ ij ∈ P, gcdWeight ij) ≤ 4*A.card*B*(M*A.card+2*W^2) := by
      refine gcd.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right B ?_))
      nlinarith
    have g : (W : ℝ)*(∑ ij ∈ P, (gcdWeight ij : ℝ)) ≤
        4*(A.card : ℝ)*B*(M*(A.card : ℝ)+2*(W : ℝ)^2) := by exact_mod_cast f
    simpa [n,mul_comm (W : ℝ)] using g
  let c : ℝ := 1/(2*(B : ℝ))
  have cp : 0 < c := by dsimp [c]; positivity
  have pairPos (ij : Slot × Slot) (hij : ij ∈ P) : ij.1 ∈ U ∧ ij.2 ∈ U :=
    mem_product.mp (mem_filter.mp hij).1
  have pc : (P.card : ℝ) ≤ (2*n)^2 := by
    have bound := card_le_card (filter_subset _ _ : P ⊆ U ×ˢ U)
    rw [card_product] at bound
    have boundNat : P.card ≤ (2*A.card)^2 := bound.trans (by
      rw [pow_two]; exact Nat.mul_le_mul countU countU)
    dsimp [n]
    exact_mod_cast boundNat
  let ratio := fun ij : Slot × Slot => (((exactList s M (label ij.1) ∩ exactList s M (label ij.2)).card : ℝ)
    / ((exactList s M (label ij.1)).card*(exactList s M (label ij.2)).card))
  have sumRatio : (∑ ij ∈ P, ratio ij) ≤
      4*(B : ℝ)^2*(4*n*B*(n/W+2*W/M)+(2*n)^2*(L : ℝ)^2/(M : ℝ)^2) := by
    have p := sum_collision_ratios_le P (fun ij => label ij.1) (fun ij => label ij.2)
      s M L c G mp cp
      (fun ij h => ⟨(range _ (us (pairPos ij h).1)).1,(range _ (us (pairPos ij h).2)).1,
        labelL _ (ut (pairPos ij h).1),labelL _ (ut (pairPos ij h).2)⟩)
      (fun ij h => ⟨by simpa [c,div_eq_mul_inv,mul_comm] using ratioLower _ (pairPos ij h).1,
        by simpa [c,div_eq_mul_inv,mul_comm] using ratioLower _ (pairPos ij h).2⟩)
      gcdBudget
    calc
      _ ≤ (G/M + P.card*((L : ℝ)^2/(M : ℝ)^2))/c^2 := p
      _ ≤ (G/M + (2*n)^2*((L : ℝ)^2/(M : ℝ)^2))/c^2 := by
        exact div_le_div_of_nonneg_right (add_le_add_left
          (mul_le_mul_of_nonneg_right pc (by positivity)) _) (by positivity)
      _ = _ := by
        dsimp [G,c]
        have wn : (W : ℝ) ≠ 0 := by positivity
        have mn : (M : ℝ) ≠ 0 := by positivity
        have bn : (B : ℝ) ≠ 0 := by positivity
        field_simp [wn,mn,bn]
        ring
  have expectation := H_le_exact_list_ratios slots s B bounds U us rank fits
  change (H M A (window s M) : ℝ) ≤
    2*n + ((((S \ U).filter (fun i => 2 ≤ (label i).primeFactors.card)).card : ℝ) +
      2 * ∑ ij ∈ P, ratio ij)*B at expectation
  rw [diff] at expectation
  exact expectation.trans
    (add_le_add_left (mul_le_mul_of_nonneg_right (add_le_add loss
      (mul_le_mul_of_nonneg_left sumRatio (by norm_num))) (Nat.cast_nonneg _)) _)

end Erdos708
