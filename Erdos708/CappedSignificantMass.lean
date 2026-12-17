import Erdos708.CappedActualAdaptive
import Erdos708.CappedLargeFirstMass

namespace Erdos708
open Finset Real

private theorem capped_higher_geometric_levels (p K : ℕ) (pp : p.Prime) :
    (∑ j ∈ range K, (1:ℝ)/(p:ℝ)^(j+1)) ≤ 1/((p:ℝ)-1) := by
  have p0 : (0:ℝ) < p := by exact_mod_cast pp.pos
  have p1 : (1:ℝ) < p := by exact_mod_cast pp.one_lt
  have ident (K : ℕ) :
      (∑ j ∈ range K, (1:ℝ)/(p:ℝ)^(j+1))+
        1/((p:ℝ)^K*((p:ℝ)-1)) = 1/((p:ℝ)-1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ]
      have step : (1:ℝ)/(p:ℝ)^(K+1)+
          1/((p:ℝ)^(K+1)*((p:ℝ)-1)) =
            1/((p:ℝ)^K*((p:ℝ)-1)) := by
        rw [pow_succ]
        field_simp [p0.ne',pow_ne_zero K p0.ne',ne_of_gt (sub_pos.mpr p1)]
        ring
      simpa only [Nat.succ_eq_add_one,add_assoc,step] using ih
  have tail : 0 ≤ (1:ℝ)/((p:ℝ)^K*((p:ℝ)-1)) :=
    div_nonneg zero_le_one (mul_nonneg (pow_nonneg p0.le _) (sub_nonneg.mpr p1.le))
  linarith only [ident K,tail]

/-- The higher levels alone have reciprocal mass at most 1/U. -/
theorem capped_external_higher_level_mass (M U : ℕ) (hu : 1 ≤ U) (um : U ≤ M) :
    (∑ p ∈ primesTo M \ primesTo U, ∑ j ∈ Icc 2 (Nat.log p M),
      (1:ℝ)/(p:ℝ)^j) ≤ 1/(U:ℝ) := by
  classical
  let P := primesTo M \ primesTo U
  have hi (p : ℕ) (hp : p ∈ P) : p ∈ Ico (U+1) (M+1) := by
    obtain ⟨hM,hU⟩ := mem_sdiff.mp hp
    have pM := mem_range.mp (mem_filter.mp hM).1
    have hlt : U < p := by
      apply lt_of_not_ge
      intro h
      exact hU (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),(mem_filter.mp hM).2⟩)
    exact mem_Ico.mpr ⟨by omega,pM⟩
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp (mem_sdiff.mp hp).1).2
  have point (p : ℕ) (hp : p ∈ P) :
      (∑ j ∈ Icc 2 (Nat.log p M), (1:ℝ)/(p:ℝ)^j) ≤ 1/((p:ℝ)*(p-1)) := by
    rw [← Nat.Ico_succ_right,sum_Ico_eq_sum_range]
    have pe : (0:ℝ) < p := by exact_mod_cast (pp p hp).pos
    have eq (j : ℕ) : (1:ℝ)/(p:ℝ)^(2+j) = (1/(p:ℝ))*(1/(p:ℝ)^(j+1)) := by
      rw [show 2+j = (j+1)+1 by omega,pow_succ]
      simp only [one_div,mul_inv_rev]
    simp_rw [eq]
    rw [← mul_sum]
    calc
      _ ≤ (1/(p:ℝ))*(1/((p:ℝ)-1)) :=
        mul_le_mul_of_nonneg_left (capped_higher_geometric_levels p _ (pp p hp)) (by positivity)
      _ = _ := by rw [← mul_div_assoc,one_div,mul_comm,← div_eq_mul_inv,div_div]
  have tail : (∑ p ∈ P, 1/((p:ℝ)*(p-1))) ≤ 1/(U:ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg hi (fun p hp _ => ?_)).trans ?_
    · have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1≤p by have := (mem_Ico.mp hp).1; omega)
      exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp'))
    let f := fun p : ℕ => -(1/((p:ℝ)-1))
    have step : ∀ p ∈ Ico (U+1) (M+1), 1/((p:ℝ)*(p-1)) = f (p+1)-f p := by
      intro p hp
      have h : (1:ℝ)<p := by exact_mod_cast (show 1<p by have := (mem_Ico.mp hp).1; omega)
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp [(show (0:ℝ)<p by linarith).ne', (sub_pos.mpr h).ne']
    rw [sum_congr rfl step, sum_Ico_sub f (Nat.add_le_add_right um 1)]
    simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_sub_neg]
    exact sub_le_self _ (by positivity)
  exact (sum_le_sum point).trans tail

noncomputable def cappedSignificantExternalMass (M U : ℕ) (κ : ℝ) (z : ℕ → ℝ) : ℝ :=
  ∑ p ∈ primesTo M \ primesTo U, ∑ j ∈ Icc 1 (Nat.log p M),
    if κ < cappedActualAtomPrice z (p,j) then (1:ℝ)/(p:ℝ)^j else 0

/-- §5 (11): separate actual significant atoms into small first powers,
large first powers, and the higher-power tail. -/
theorem capped_significant_external_mass (M U : ℕ) (κ ell a : ℝ) (z : ℕ → ℝ)
    (hu : 1 ≤ U) (um : U ≤ M) (m1 : 1 < M)
    (κ0 : 0 < κ) (κ1 : κ ≤ 1) (e1 : 1 ≤ ell) (ek : 1/ell^2 ≤ κ)
    (large : 4 ≤ (M:ℝ)^(κ/4)) (price : ∀ p ∈ primesTo M, z p ≤ 1)
    (small : reciprocalMass ((primesTo M).filter
      (fun p => U<p ∧ (p:ℝ)≤(M:ℝ)^(κ/4) ∧ κ<z p)) ≤ a) :
    cappedSignificantExternalMass M U κ z ≤
      a+(log 8+2*log ell+10/log 2)+1/(U:ℝ) := by
  classical
  let P := primesTo M \ primesTo U
  let Q := P.filter (fun p => κ < z p)
  let Ql := Q.filter (fun p : ℕ => (M:ℝ)^(κ/4) < (p:ℝ))
  have pData (p : ℕ) (hp : p ∈ P) : p.Prime ∧ U<p ∧ p≤M := by
    obtain ⟨hM,hU⟩ := mem_sdiff.mp hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hM
    refine ⟨hp,lt_of_not_ge (fun h => hU (mem_filter.mpr
      ⟨mem_range.mpr (by omega),hp⟩)),?_⟩
    exact Nat.le_of_lt_succ (mem_range.mp hm)
  have each (p : ℕ) (hp : p ∈ P) :
      (∑ j ∈ Icc 1 (Nat.log p M), if κ < cappedActualAtomPrice z (p,j) then
        (1:ℝ)/(p:ℝ)^j else 0) ≤
      (if κ < z p then (1:ℝ)/p else 0) +
        ∑ j ∈ Icc 2 (Nat.log p M), (1:ℝ)/(p:ℝ)^j := by
    obtain ⟨pp,_,pm⟩ := pData p hp
    have log1 : 1 ≤ Nat.log p M :=
      (Nat.pow_le_iff_le_log pp.one_lt (by omega)).mp (by simpa using pm)
    have eq : Icc 1 (Nat.log p M) = insert 1 (Icc 2 (Nat.log p M)) := by
      ext j
      simp only [mem_Icc,mem_insert]
      omega
    rw [eq,sum_insert (by simp)]
    have first : cappedActualAtomPrice z (p,1) = z p := by
      simpa [cappedActualAtomPrice] using min_eq_left (price p (mem_sdiff.mp hp).1)
    rw [first,pow_one]
    exact add_le_add_left (sum_le_sum (fun j _ => by split; exact le_rfl; positivity)) _
  have cs : (∑ p ∈ P, if κ < z p then (1:ℝ)/p else 0) = reciprocalMass Q := by
    rw [← sum_filter]
    rfl
  have split : reciprocalMass Q = reciprocalMass Ql +
      reciprocalMass ((primesTo M).filter
        (fun p => U<p ∧ (p:ℝ)≤(M:ℝ)^(κ/4) ∧ κ<z p)) := by
    have e : Q.filter (fun p : ℕ => ¬(M:ℝ)^(κ/4) < (p:ℝ)) =
        (primesTo M).filter (fun p => U<p ∧ (p:ℝ)≤(M:ℝ)^(κ/4) ∧ κ<z p) := by
      ext p
      simp only [Q,P,mem_filter,mem_sdiff,not_lt]
      constructor
      · rintro ⟨⟨⟨hm,hu'⟩,hp⟩,lo⟩
        exact ⟨hm,(pData p (mem_sdiff.mpr ⟨hm,hu'⟩)).2.1,lo,hp⟩
      · rintro ⟨hm,hi,lo,hp⟩
        refine ⟨⟨⟨hm,?_⟩,hp⟩,lo⟩
        intro h
        have := mem_range.mp (mem_filter.mp h).1
        omega
    unfold reciprocalMass
    rw [← e]
    exact (sum_filter_add_sum_filter_not Q _ _).symm
  have lm := capped_large_first_prime_mass M κ ell m1 κ0 κ1 e1 ek large Ql (by
    intro p hp
    obtain ⟨hq,lg⟩ := mem_filter.mp hp
    obtain ⟨pp,_,mr⟩ := pData p (mem_filter.mp hq).1
    exact ⟨pp,lg,mr⟩)
  have tail := capped_external_higher_level_mass M U hu um
  unfold cappedSignificantExternalMass
  refine (sum_le_sum each).trans ?_
  rw [sum_add_distrib,cs,split]
  change reciprocalMass Ql ≤ _ at lm
  linarith only [lm,small,tail]

end Erdos708

