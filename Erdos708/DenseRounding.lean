import Erdos708.FractionalRounding
import Erdos708.MultipleCounts
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Log

namespace Erdos708
open Finset

/-- The fractional cost of assigning weight one on V and t on its complement. -/
theorem saturated_bank_weight_sum (I V : Finset ℕ) (sub : V ⊆ I) (t : ℝ) :
    (∑ b ∈ I, if b ∈ V then 1 else t) = t*(I.card : ℝ)+(1-t)*(V.card : ℝ) := by
  classical
  have eq (b : ℕ) : (if b ∈ V then (1 : ℝ) else t) = t+(if b ∈ V then 1-t else 0) := by
    by_cases h : b ∈ V <;> simp [h]
  simp_rw [eq,sum_add_distrib]
  rw [← sum_filter]
  have equal : I.filter (· ∈ V) = V := by
    ext b
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
  rw [equal]
  simp [nsmul_eq_mul]
  ring

/-- The two-weight cover and its LP rounding, conditional on a bank
containing the multiple sets of all saturated levels. -/
theorem H_le_of_saturated_bank (A V : Finset ℕ) (M s : ℕ) (t : ℝ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (sub : V ⊆ window s M) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (saturated : ∀ p, p.Prime → ∀ j, 0 < j → p^j ≤ M →
      t*((M/(p^j) : ℕ) : ℝ) < countLevel A (p^j) →
      ∀ b ∈ window s M, p^j ∣ b → b ∈ V) :
    (H M A (window s M) : ℝ) ≤ t*M+(1-t)*(V.card : ℝ) +
      ((primesTo M).sigma (exponentsTo M)).card := by
  let I := window s M
  let x := fun b : ℕ => if b ∈ V then (1 : ℝ) else t
  have low (b : ℕ) : t ≤ x b := by dsimp [x]; split <;> first | exact t1 | exact le_rfl
  have box (b : ℕ) (_ : b ∈ I) : 0 ≤ x b ∧ x b ≤ 1 := by
    dsimp [x]
    split
    · norm_num
    · exact ⟨t0,t1⟩
  have rows (p : ℕ) (pp : p.Prime) (j : ℕ) (jp : 0 < j) (cap : p^j ≤ M) :
      (countLevel A (p^j) : ℝ) ≤ ∑ b ∈ I, if p^j ∣ b then x b else 0 := by
    let q := p^j
    change (countLevel A q : ℝ) ≤ ∑ b ∈ I, if q ∣ b then x b else 0
    rw [← sum_filter]
    by_cases h : t*((M/q : ℕ) : ℝ) < countLevel A q
    · have all : ∀ b ∈ I.filter (q ∣ ·), x b = 1 := fun b hb => by
        have bm := mem_filter.mp hb
        simp [x,saturated p pp j jp cap h b bm.1 bm.2]
      rw [sum_congr rfl all, sum_const,nsmul_eq_mul,mul_one]
      exact_mod_cast whole_window_covers s bounds p pp j jp cap
    · have countLo := (countLevel_window_error s M q (pow_pos pp.pos _)).1
      have countR : ((M/q : ℕ) : ℝ) ≤ (countLevel I q : ℝ) := by exact_mod_cast countLo
      have g : (t * (countLevel I q : ℝ)) ≤ ∑ b ∈ I.filter (q ∣ ·), x b := by
        rw [show t*(countLevel I q : ℝ) = ∑ _ ∈ I.filter (q ∣ ·), t by
          simp [countLevel,nsmul_eq_mul,mul_comm]]
        exact sum_le_sum fun b _ => low b
      exact (le_of_not_gt h).trans ((mul_le_mul_of_nonneg_left countR t0).trans g)
  have h := H_le_fractional_level_cover A M s x box rows
  have size : I.card = M := by simp [I,window]
  change _ ≤ (∑ b ∈ I, if b ∈ V then 1 else t) + _ at h
  rw [saturated_bank_weight_sum I V sub t,size] at h
  exact h

/-- Counting the union of the selected multiple sets costs their
reciprocal-modulus sum times M plus the number of selected moduli. -/
theorem saturated_bank_card_bound (P : Finset ℕ) (d : ℕ → ℕ) (M s : ℕ)
    (pos : ∀ p ∈ P, 0 < d p) :
    ((P.biUnion (fun p => (window s M).filter (d p ∣ ·))).card : ℝ) ≤
      (M : ℝ)*(∑ p ∈ P, 1/(d p : ℝ)) + P.card := by
  classical
  have cards := card_biUnion_le (s := P) (t := fun p => (window s M).filter (d p ∣ ·))
  have cast : ((P.biUnion (fun p => (window s M).filter (d p ∣ ·))).card : ℝ) ≤
      ∑ p ∈ P, (countLevel (window s M) (d p) : ℝ) := by exact_mod_cast cards
  refine cast.trans ?_
  rw [mul_sum, show (P.card : ℝ) = ∑ _ ∈ P, (1 : ℝ) by simp, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have h := (countLevel_window_error s M (d p) (pos p hp)).2
  have hr : (countLevel (window s M) (d p) : ℝ) ≤ ((M / d p : ℕ) : ℝ)+1 := by exact_mod_cast h
  have dr : (0 : ℝ) < d p := by exact_mod_cast pos p hp
  have e : ((M/d p : ℕ) : ℝ) ≤ (M : ℝ)/d p :=
    (le_div_iff₀ dr).mpr (by exact_mod_cast Nat.div_mul_le_self M (d p))
  simpa [div_eq_mul_inv] using hr.trans (add_le_add_right e 1)


noncomputable def saturatedExponents (A : Finset ℕ) (M p : ℕ) (t : ℝ) : Finset ℕ :=
  (exponentsTo M p).filter (fun j => t*((M/(p^j) : ℕ) : ℝ) < countLevel A (p^j))

/-- The smallest saturated exponent for each prime. The default is
irrelevant when no exponent is saturated. -/
noncomputable def firstSaturatedPower (A : Finset ℕ) (M : ℕ) (t : ℝ) (p : ℕ) : ℕ :=
  if h : (saturatedExponents A M p t).Nonempty then p^((saturatedExponents A M p t).min' h)
  else 1

/-- Quantitative reduction of the dense case to the reciprocal sum
over the first saturated powers. -/
theorem H_le_saturation_sum (A : Finset ℕ) (M s : ℕ) (t : ℝ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    let P := (primesTo M).filter (fun p => (saturatedExponents A M p t).Nonempty)
    let S := ∑ p ∈ P, 1/(firstSaturatedPower A M t p : ℝ)
    (H M A (window s M) : ℝ) ≤ (t+(1-t)*S)*M+(1-t)*P.card+
      ((primesTo M).sigma (exponentsTo M)).card := by
  classical
  dsimp only
  let P := (primesTo M).filter (fun p => (saturatedExponents A M p t).Nonempty)
  let d := firstSaturatedPower A M t
  let I := window s M
  let V := P.biUnion (fun p => I.filter (d p ∣ ·))
  have sub : V ⊆ I := biUnion_subset.mpr fun _ _ => filter_subset _ _
  have prime (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
  have pos (p : ℕ) (hp : p ∈ P) : 0 < d p := by
    simp only [d,firstSaturatedPower,dif_pos (mem_filter.mp hp).2]
    exact pow_pos (prime p hp).pos _
  have saturated (p : ℕ) (pp : p.Prime) (j : ℕ) (jp : 0 < j) (cap : p^j ≤ M)
      (h : t*((M/(p^j) : ℕ) : ℝ) < countLevel A (p^j))
      (b : ℕ) (hb : b ∈ I) (hbq : p^j ∣ b) : b ∈ V := by
    have pm : p ≤ M := (Nat.le_pow jp).trans cap
    have jm : j ≤ M := (Nat.lt_pow_self pp.one_lt).le.trans cap
    have js : j ∈ saturatedExponents A M p t :=
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨jp,jm⟩,cap⟩,h⟩
    have hp : p ∈ P := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le pm),pp⟩,⟨j,js⟩⟩
    have hmin := min'_le (saturatedExponents A M p t) j js
    have hd : d p ∣ p^j := by
      simp only [d,firstSaturatedPower,dif_pos (mem_filter.mp hp).2]
      exact pow_dvd_pow p hmin
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hb,hd.trans hbq⟩⟩
  refine (H_le_of_saturated_bank A V M s t bounds sub t0 t1 saturated).trans ?_
  calc
    _ ≤ t*M+(1-t)*((M : ℝ)*(∑ p ∈ P, 1/(d p : ℝ))+P.card)+
        ((primesTo M).sigma (exponentsTo M)).card :=
      add_le_add_right (add_le_add_left (mul_le_mul_of_nonneg_left
        (saturated_bank_card_bound P d M s pos) (sub_nonneg.mpr t1)) _) _
    _ = _ := by change _ = (t+(1-t)*(∑ p ∈ P, 1/(d p : ℝ)))*M+(1-t)*P.card+_; ring


/-- The number of level constraints is the number of primes plus at
most sqrt(M)·log₂(M) higher prime powers. -/
theorem prime_power_level_count_le (M : ℕ) (mp : 0 < M) :
    ((primesTo M).sigma (exponentsTo M)).card ≤
      (primesTo M).card + M.sqrt * Nat.log 2 M := by
  let P := primesTo M
  let J := fun p => Nat.log p M
  have prime (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2
  have exponents (p : ℕ) (hp : p ∈ P) : exponentsTo M p = Icc 1 (J p) := by
    have pp := prime p hp
    have jm : J p ≤ M :=
      (Nat.lt_pow_self (n := J p) pp.one_lt).le.trans (Nat.pow_log_le_self p mp.ne')
    ext j
    simp only [exponentsTo,mem_filter,mem_Icc,Nat.pow_le_iff_le_log pp.one_lt mp.ne']
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans jm⟩,h.2⟩⟩
  have first : (P.sigma (exponentsTo M)).card = ∑ p ∈ P, J p := by
    rw [card_sigma]
    exact sum_congr rfl fun p hp => by rw [exponents p hp]; simp [Nat.card_Icc]
  let Q := P.filter (fun p => p ≤ M.sqrt)
  have per (p : ℕ) (hp : p ∈ P) : J p ≤ 1 + if p ∈ Q then Nat.log 2 M else 0 := by
    have pp := prime p hp
    by_cases small : p ≤ M.sqrt
    · simp [Q,hp,small]
      exact (Nat.log_anti_left (by decide) pp.two_le).trans (Nat.le_add_left _ _)
    · simp [Q,small]
      apply le_of_not_gt
      intro high
      have h := (Nat.pow_le_pow_right pp.pos (show 2 ≤ J p by omega)).trans
        (Nat.pow_log_le_self p mp.ne')
      exact small (Nat.le_sqrt'.mpr h)
  have qc : Q.card ≤ M.sqrt := by
    have sub : Q ⊆ Icc 1 M.sqrt := fun p hp =>
      mem_Icc.mpr ⟨(prime p (mem_filter.mp hp).1).pos,(mem_filter.mp hp).2⟩
    simpa using card_le_card sub
  rw [first]
  refine (sum_le_sum per).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one, sum_const,
    Nat.nsmul_eq_mul]
  have eq : P.filter (· ∈ Q) = Q := by
    ext p
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  rw [eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ qc) _


/-- The dense estimate after inserting a reciprocal-sum gap ρ. The
finite error term makes the remaining asymptotic inputs explicit. -/
theorem H_le_dense_of_reciprocal_gap (A : Finset ℕ) (M s : ℕ) (t ρ : ℝ)
    (mp : 0 < M) (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (gap : (∑ p ∈ (primesTo M).filter (fun p => (saturatedExponents A M p t).Nonempty),
      1/(firstSaturatedPower A M t p : ℝ)) ≤ 1-ρ) :
    (H M A (window s M) : ℝ) ≤
      (1-(1-t)*ρ)*M + 2*((primesTo M).card : ℝ) + (M.sqrt : ℝ)*Nat.log 2 M := by
  let P := (primesTo M).filter (fun p => (saturatedExponents A M p t).Nonempty)
  have pCount : (P.card : ℝ) ≤ (primesTo M).card := by
    exact_mod_cast card_filter_le (primesTo M) (fun p => (saturatedExponents A M p t).Nonempty)
  have LCount : (((primesTo M).sigma (exponentsTo M)).card : ℝ) ≤
      ((primesTo M).card : ℝ) + (M.sqrt : ℝ)*Nat.log 2 M := by
    exact_mod_cast prime_power_level_count_le M mp
  have gapCoeff : t+(1-t)*(∑ p ∈ P, 1/(firstSaturatedPower A M t p : ℝ)) ≤ 1-(1-t)*ρ := by
    have le := mul_le_mul_of_nonneg_left gap (sub_nonneg.mpr t1)
    change (1-t)*(∑ p ∈ P, 1/(firstSaturatedPower A M t p : ℝ)) ≤ _ at le
    nlinarith only [le]
  have e := H_le_saturation_sum A M s t bounds t0 t1
  dsimp only at e
  apply e.trans
  have pc := mul_le_mul_of_nonneg_left pCount (sub_nonneg.mpr t1)
  have pc' := mul_le_of_le_one_left (Nat.cast_nonneg (α := ℝ) (primesTo M).card)
    (show 1-t ≤ 1 by linarith)
  have main := mul_le_mul_of_nonneg_right gapCoeff (Nat.cast_nonneg (α := ℝ) M)
  change (t+(1-t)*(∑ p ∈ P, 1/(firstSaturatedPower A M t p : ℝ)))*M+
    (1-t)*P.card+(((primesTo M).sigma (exponentsTo M)).card : ℝ) ≤ _
  linarith only [pc,pc',main,LCount]

end Erdos708
