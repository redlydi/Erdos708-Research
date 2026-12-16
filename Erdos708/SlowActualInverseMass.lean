import Erdos708.SlowActualSurvivors

namespace Erdos708
open Finset
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§10, the inference from (14) to (15). Remove the actual two largest
priced external primes. Every remaining prime has cube at most the
canonical source row, and its total source occurrence count is at most
M/p. The global inverse comparison (14) is a separate obligation.

Candidate pending GitHub CI compilation and foundational audit.
-/

private theorem slow_inverse_sup_mem (S : Finset ℕ) (ne : S.Nonempty) :
    S.sup id ∈ S := by
  obtain ⟨p,hp,eq⟩ := exists_mem_eq_sup S ne id
  simpa only [eq,id_eq] using hp

/-- §10, (14) to (15): the actual second-largest-prime residual is
bounded by the intermediate-prime reciprocal price mass. -/
theorem slow_actual_inverse_residual_mass (M U : ℕ) (D : Finset ℕ) (z : ℕ → ℝ)
    (src : D ⊆ window 0 M)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) :
    let P := (primesTo M).filter (fun p => U < p ∧ 0 < z p)
    let R := fun a => P.filter (· ∣ a)
    let q := fun a => ((R a).erase ((R a).sup id)).sup id
    (∑ a ∈ D, if 2 ≤ (R a).card then max ((R a).sum z-z (q a)-1) 0 else 0) ≤
      (M:ℝ)*(∑ p ∈ (primesTo M).filter (fun p => U < p ∧ p^3 ≤ M), z p/p) := by
  classical
  intro P R q
  let B := (primesTo M).filter (fun p => U < p ∧ p^3 ≤ M)
  have nonneg (p : ℕ) (pb : p ∈ B) : 0 ≤ z p := (price p (mem_filter.mp pb).1).1
  have point (a : ℕ) (ad : a ∈ D) :
      (if 2 ≤ (R a).card then max ((R a).sum z-z (q a)-1) 0 else 0) ≤
        ∑ p ∈ B.filter (· ∣ a), z p := by
    by_cases rank : 2 ≤ (R a).card
    · rw [if_pos rank]
      let S := R a
      let p₁ := S.sup id
      have sn : S.Nonempty := card_pos.mp (by change 0 < (R a).card; omega)
      have p₁s : p₁ ∈ S := slow_inverse_sup_mem S sn
      let T := S.erase p₁
      have tn : T.Nonempty := card_pos.mp (by
        change 0 < (S.erase p₁).card
        rw [card_erase_of_mem p₁s]
        change 2 ≤ S.card at rank
        omega)
      let p₂ := T.sup id
      have p₂t : p₂ ∈ T := slow_inverse_sup_mem T tn
      let V := T.erase p₂
      have vs : V ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
      have ps (p : ℕ) (hs : p ∈ S) :
          p ∈ primesTo M ∧ U < p ∧ 0 < z p ∧ p ∣ a := by
        obtain ⟨pp,pd⟩ := mem_filter.mp hs
        obtain ⟨pm,pu,zp⟩ := mem_filter.mp pp
        exact ⟨pm,pu,zp,pd⟩
      have ap : 0 < a := (mem_Ioc.mp (src ad)).1
      have div : S.prod id ∣ a := by
        have incl : S ⊆ a.primeFactors := by
          intro p hs
          exact Nat.mem_primeFactors.mpr
            ⟨(mem_filter.mp (ps p hs).1).2,(ps p hs).2.2.2,ap.ne'⟩
        exact (prod_dvd_prod_of_subset S a.primeFactors id incl).trans
          (by simpa using Nat.prod_primeFactors_dvd a)
      have aM : a ≤ M := by simpa only [zero_add] using (mem_Ioc.mp (src ad)).2
      have fit : S.prod id ≤ M := (Nat.le_of_dvd ap div).trans aM
      have vp : 0 < V.prod id := prod_pos (fun p hp =>
        (mem_filter.mp (ps p (vs hp)).1).2.pos)
      have prodEq : S.prod id = p₁*p₂*V.prod id := by
        have e₁ : T.prod id*p₁ = S.prod id := prod_erase_mul S id p₁s
        have e₂ : V.prod id*p₂ = T.prod id := prod_erase_mul T id p₂t
        rw [← e₁,← e₂]
        ring
      have sumEq : S.sum z = z p₁+z p₂+V.sum z := by
        have e₁ : T.sum z+z p₁ = S.sum z := sum_erase_add S z p₁s
        have e₂ : V.sum z+z p₂ = T.sum z := sum_erase_add T z p₂t
        linarith only [e₁,e₂]
      have included : V ⊆ B.filter (· ∣ a) := by
        intro p hp
        have ph := ps p (vs hp)
        have first : p ≤ p₁ := le_sup (f := id) (vs hp)
        have second : p ≤ p₂ := le_sup (f := id) (mem_of_mem_erase hp)
        have rest : p ≤ V.prod id := Nat.le_of_dvd vp (dvd_prod_of_mem id hp)
        have cube : p^3 ≤ M := by
          calc
            p^3 = p*p*p := by ring
            _ ≤ p₁*p₂*V.prod id := Nat.mul_le_mul (Nat.mul_le_mul first second) rest
            _ = S.prod id := prodEq.symm
            _ ≤ M := fit
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨ph.1,ph.2.1,cube⟩,ph.2.2.2⟩
      have cost : V.sum z ≤ ∑ p ∈ B.filter (· ∣ a), z p :=
        sum_le_sum_of_subset_of_nonneg included (fun p hp _ => nonneg p (mem_filter.mp hp).1)
      have bound : z p₁ ≤ 1 := (price p₁ (ps p₁ p₁s).1).2
      have positive : 0 ≤ V.sum z := sum_nonneg (fun p hp => (ps p (vs hp)).2.2.1.le)
      have residual : max (S.sum z-z p₂-1) 0 ≤ V.sum z := by
        apply max_le
        · linarith only [sumEq,bound]
        · exact positive
      exact residual.trans cost
    · rw [if_neg rank]
      exact sum_nonneg (fun p hp => nonneg p (mem_filter.mp hp).1)
  have occurrence (p : ℕ) (pb : p ∈ B) :
      ((D.filter (p ∣ ·)).card:ℝ) ≤ (M:ℝ)/p := by
    have pp := (mem_filter.mp (mem_filter.mp pb).1).2
    have pr : (0:ℝ) < p := by exact_mod_cast pp.pos
    have size := card_le_card (filter_subset_filter (p ∣ ·) src)
    change _ ≤ countLevel (window 0 M) p at size
    rw [countLevel_window 0 M p pp.pos] at size
    simp only [Nat.zero_add,Nat.zero_div,Nat.sub_zero] at size
    have realSize : ((D.filter (p ∣ ·)).card:ℝ) ≤ (M/p:ℕ) := by exact_mod_cast size
    have floor : ((M/p:ℕ):ℝ) ≤ (M:ℝ)/p := by
      apply (le_div_iff₀ pr).mpr
      exact_mod_cast Nat.div_mul_le_self M p
    exact realSize.trans floor
  calc
    _ ≤ ∑ a ∈ D, ∑ p ∈ B.filter (· ∣ a), z p := sum_le_sum point
    _ = ∑ p ∈ B, ((D.filter (p ∣ ·)).card:ℝ)*z p := by
      simp_rw [sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ B, ((M:ℝ)/p)*z p := sum_le_sum (fun p pb =>
      mul_le_mul_of_nonneg_right (occurrence p pb) (nonneg p pb))
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring

end
end Erdos708
