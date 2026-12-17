import Erdos708.AnchorLoss

namespace Erdos708
open Finset

def siftRows (S P : Finset ℕ) := S.filter fun a => ∀ p ∈ P, ¬p ∣ a

noncomputable def sieveProd (P : Finset ℕ) (t : ℝ) := ∏ p ∈ P, (1 + t/p)

private theorem sift_step (S P : Finset ℕ) (d p : ℕ) (co : Nat.Coprime d p) :
    (countLevel (siftRows S (insert p P)) d : ℝ) =
    (countLevel (siftRows S P) d : ℝ) - countLevel (siftRows S P) (d*p) := by
  classical
  simp only [countLevel,siftRows,filter_filter,← sum_boole,← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  have h : d*p ∣ a ↔ d ∣ a ∧ p ∣ a :=
    ⟨fun b => ⟨(dvd_mul_right d p).trans b,(dvd_mul_left p d).trans b⟩,
     fun b => co.mul_dvd_of_dvd_of_dvd b.1 b.2⟩
  by_cases x : p ∣ a <;> simp [h,x]

private theorem prod_lower (P : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ sieveProd P t :=
  by
    unfold sieveProd
    simpa using (prod_le_prod (s := P) (f := fun _ => (1:ℝ)) (g := fun i : ℕ => 1+t/i)
      (fun i _ => zero_le_one) (fun i _ => le_add_of_nonneg_right (by positivity)))

/-- Truncated sieve with separate absolute and proportional input errors.
The second pass can use the first sifted set as S. -/
theorem sieve_pass (S Q P : Finset ℕ) (d k : ℕ) (H E F t : ℝ)
    (hp : 0 ≤ H) (ep : 0 ≤ E) (fp : 0 ≤ F) (tp : 0 < t)
    (base : ∀ r : ℕ, 0 < r → (∀ q ∈ Q, Nat.Coprime r q) →
      |(countLevel S r : ℝ) - H/r| ≤ E + F/r)
    (pr : ∀ p ∈ P, p.Prime) (sep : ∀ p ∈ P, ∀ q ∈ Q, Nat.Coprime p q)
    (dp : 0 < d) (dq : ∀ q ∈ Q, Nat.Coprime d q) (cd : ∀ p ∈ P, Nat.Coprime d p) :
    |(countLevel (siftRows S P) d : ℝ) - H*sieveProd P (-1)/d| ≤
      E*((P.card:ℝ)+1)^k + (F*sieveProd P 1 + H/t^k*sieveProd P t)/d := by
  induction P using Finset.induction_on generalizing d k with
  | empty =>
    simpa [sieveProd,siftRows] using (base d dp dq).trans
      (show E + F/d ≤ E + (F + H/t^k)/d from by
        gcongr; exact le_add_of_nonneg_right (by positivity))
  | @insert p P np ih =>
    have dr : (0:ℝ) < d := by exact_mod_cast dp
    cases k with
    | zero =>
      rw [pow_zero,pow_zero,mul_one,div_one]
      generalize insert p P = T at *
      have lo : 0 ≤ sieveProd T (-1) := by
        apply prod_nonneg
        intro i hi
        have ip : (1:ℝ) ≤ i := by exact_mod_cast (pr i hi).pos
        rw [neg_div,← sub_eq_add_neg]
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr ip)
      have hi : sieveProd T (-1) ≤ 1 := by
        apply prod_le_one
        · intro i h
          have ip : (1:ℝ) ≤ i := by exact_mod_cast (pr i h).pos
          rw [neg_div,← sub_eq_add_neg]
          exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr ip)
        · intro i _
          rw [neg_div,← sub_eq_add_neg]
          exact sub_le_self _ (by positivity)
      have sub : (countLevel (siftRows S T) d : ℝ) ≤ countLevel S d :=
        Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))
      have m : F + H ≤ F*sieveProd T 1 + H*sieveProd T t := by
        exact add_le_add (le_mul_of_one_le_right fp (prod_lower T zero_le_one))
          (le_mul_of_one_le_right hp (prod_lower T tp.le))
      have b := div_le_div_of_nonneg_right m dr.le
      rw [add_div] at b
      apply abs_le.mpr
      constructor
      · linarith only [b,div_le_div_of_nonneg_right (mul_le_of_le_one_right hp hi) dr.le,
          Nat.cast_nonneg (α := ℝ) (countLevel (siftRows S T) d), ep, div_nonneg fp dr.le]
      · linarith only [b,sub,(abs_le.mp (base d dp dq)).2, div_nonneg hp dr.le,
          div_nonneg (mul_nonneg hp lo) dr.le]
    | succ k =>
      have mem : p ∈ insert p P := mem_insert_self _ _
      have inc := subset_insert p P
      have prime := pr p mem
      have a := ih d (k+1) (fun q h => pr q (inc h)) (fun q h => sep q (inc h))
        dp dq (fun q h => cd q (inc h))
      have b := ih (d*p) k (fun q h => pr q (inc h)) (fun q h => sep q (inc h))
        (Nat.mul_pos dp prime.pos) (fun q h => Nat.coprime_mul_iff_left.mpr ⟨dq q h,sep p mem q h⟩)
        (fun q h => Nat.coprime_mul_iff_left.mpr ⟨cd q (inc h),
          (Nat.coprime_primes prime (pr q (inc h))).mpr (by rintro rfl; contradiction)⟩)
      have pp : (0:ℝ) < p := by exact_mod_cast prime.pos
      have step (u : ℝ) : sieveProd (insert p P) u = (1+u/p)*sieveProd P u :=
        prod_insert np
      rw [sift_step S P d p (cd p mem), step, step, step,card_insert_of_not_mem np,Nat.cast_add,
        Nat.cast_one]
      rw [Nat.cast_mul] at b
      have h := (abs_sub _ _).trans (add_le_add a b)
      refine le_trans (le_of_eq ?_) (h.trans ?_)
      · congr 1
        field_simp; ring
      · have u : ((P.card:ℝ)+1)^k ≤ ((P.card:ℝ)+1+1)^k := by gcongr; linarith
        have v := mul_le_mul_of_nonneg_left u
          (show 0 ≤ E*((P.card:ℝ)+1+1) by positivity)
        simp only [pow_succ]
        apply le_of_sub_nonneg
        convert sub_nonneg.mpr v using 1
        field_simp; ring

private theorem window_remainder (s M r : ℕ) (rp : 0 < r) :
    |(countLevel (window s M) r : ℝ) - (M:ℝ)/r| ≤ 1 := by
  obtain ⟨a,b⟩ := countLevel_window_error s M r rp
  have rr : (0:ℝ) < r := by exact_mod_cast rp
  have lo : (M:ℝ)/r ≤ ((M/r:ℕ):ℝ)+1 := by
    rw [div_le_iff₀ rr]
    exact_mod_cast (Nat.lt_mul_div_succ M rp).le.trans_eq (Nat.mul_comm _ _)
  have hi : ((M/r:ℕ):ℝ) ≤ (M:ℝ)/r :=
    (le_div_iff₀ rr).mpr (by exact_mod_cast Nat.div_mul_le_self M r)
  have x : ((M/r:ℕ):ℝ) ≤ (countLevel (window s M) r:ℝ) := by exact_mod_cast a
  have y : (countLevel (window s M) r:ℝ) ≤ ((M/r:ℕ):ℝ)+1 := by exact_mod_cast b
  exact abs_le.mpr ⟨by linarith,by linarith⟩

private theorem density_nn (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) :
    0 ≤ sieveProd P (-1) := by
  apply prod_nonneg
  intro i hi
  have ip : (1:ℝ) ≤ i := by exact_mod_cast (pr i hi).pos
  rw [neg_div,← sub_eq_add_neg]
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr ip)

/-- Two blocks of primes with independently chosen truncation depths.
Uniform in the shift and any coprime prefix, including singleton and pair moduli. -/
theorem two_block_sieve (s M d j k : ℕ) (Q P : Finset ℕ) (t u : ℝ)
    (tp : 0 < t) (up : 0 < u) (dp : 0 < d)
    (pq : ∀ q ∈ Q, q.Prime) (pp : ∀ p ∈ P, p.Prime) (dis : Disjoint P Q)
    (dq : ∀ q ∈ Q, Nat.Coprime d q) (cd : ∀ p ∈ P, Nat.Coprime d p) :
    |(countLevel (siftRows (siftRows (window s M) Q) P) d : ℝ) -
      M*sieveProd Q (-1)*sieveProd P (-1)/d| ≤
      ((Q.card:ℝ)+1)^j*((P.card:ℝ)+1)^k +
      (M/t^j*sieveProd Q t*sieveProd P 1 +
       M*sieveProd Q (-1)/u^k*sieveProd P u)/d := by
  have base (r : ℕ) (rp : 0 < r) (_ : ∀ q ∈ (∅ : Finset ℕ), Nat.Coprime r q) :
      |(countLevel (window s M) r : ℝ) - (M:ℝ)/r| ≤ 1 + (0:ℝ)/r := by
    simpa using window_remainder s M r rp
  have f := prod_lower Q tp.le
  apply sieve_pass _ Q _ _ _ _ _ _ _ (mul_nonneg (Nat.cast_nonneg _) (density_nn Q pq))
    (by positivity) (mul_nonneg (by positivity) (zero_le_one.trans f)) up _ pp _ dp dq cd
  · intro r rp rc
    simpa using sieve_pass (window s M) ∅ Q r j M 1 0 t (Nat.cast_nonneg _) zero_le_one
      le_rfl tp base pq (by simp) rp (by simp) rc
  · intro p hp q hq
    exact (Nat.coprime_primes (pp p hp) (pq q hq)).mpr
      (by rintro rfl; exact disjoint_left.mp dis hp hq)

end Erdos708
