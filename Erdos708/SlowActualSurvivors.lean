import Erdos708.SlowActualRare

namespace Erdos708
open Finset Filter
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§5 (insignificant source price), §7 (survivors of both rare exclusions),
and §8 (the regular-product geometry used by the large-rare payment).
-/

/-- External prime divisibility is unchanged by removing the exact
small-prime profile. -/
theorem slow_actual_external_profile_dvd (M U a p : ℕ) (ap : 0 < a)
    (pq : p ∈ (primesTo M).filter (fun p => U < p)) :
    p ∣ a ↔ p ∣ a/slowActualProfile U a := by
  have prof := slowActualProfile_spec U a ap
  have pp := (mem_filter.mp (mem_filter.mp pq).1).2
  have ph : ¬p ∣ slowActualProfile U a := by
    intro pd
    have pu := prof.2.2.1 p pp pd
    have le := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp pu).1)
    exact (not_lt_of_ge le) (mem_filter.mp pq).2
  constructor
  · intro pd
    have d : p ∣ (a/slowActualProfile U a)*slowActualProfile U a := by
      rwa [Nat.div_mul_cancel prof.2.1]
    exact (pp.dvd_mul.mp d).resolve_right ph
  · intro pd
    exact pd.trans ⟨slowActualProfile U a, (Nat.div_mul_cancel prof.2.1).symm⟩

/-- §5: the insignificant source contribution costs at most its rank
times the original significance threshold. -/
theorem slow_actual_significant_load_approximation
    (M U a : ℕ) (κ R : ℝ) (z : ℕ → ℝ)
    (ap : 0 < a) (um : U ≤ M) (kn : 0 ≤ κ)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (sf : ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) :
    let h := slowActualProfile U a
    let Q := (primesTo M).filter (fun p => U < p)
    let P := Q.filter (fun p => κ < z p)
    ((Q.filter (· ∣ a/h)).card:ℝ) ≤ R →
    slowActualLoad M z a ≤ slowActualLoad U z h+
      (P.filter (· ∣ a)).sum z+κ*R := by
  classical
  intro h Q P rank
  let W := Q.filter (· ∣ a/h)
  let S := P.filter (· ∣ a/h)
  have sub : S ⊆ W := by
    intro p ps
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp ps).1).1,(mem_filter.mp ps).2⟩
  have identity := (slow_actual_profile_load M U a Q z um ap price (Subset.refl Q)).2 sf
  have same : P.filter (· ∣ a) = S := by
    ext p
    simp only [S,mem_filter]
    exact and_congr_right fun pp => slow_actual_external_profile_dvd M U a p ap
      (mem_filter.mp pp).1
  have each (p : ℕ) (pw : p ∈ W\S) : z p ≤ κ := by
    obtain ⟨pw,notS⟩ := mem_sdiff.mp pw
    apply le_of_not_gt
    intro high
    exact notS (mem_filter.mpr
      ⟨mem_filter.mpr ⟨(mem_filter.mp pw).1,high⟩,(mem_filter.mp pw).2⟩)
  have included : ((W\S).card:ℝ) ≤ (W.card:ℝ) := by
    exact_mod_cast card_le_card (sdiff_subset : W\S ⊆ W)
  have count : ((W\S).card:ℝ) ≤ R := included.trans rank
  have remainder : (W\S).sum z ≤ κ*R := by
    calc
      _ ≤ ∑ _p ∈ W\S, κ := sum_le_sum each
      _ = κ*((W\S).card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left count kn
  have split : (W\S).sum z+S.sum z = W.sum z := sum_sdiff sub
  rw [same]
  change slowActualLoad M z a = slowActualLoad U z h+W.sum z at identity
  linarith only [identity,split,remainder]

/-- §§7–8: absence from the two actual rare exceptions gives a unique
rare divisor and the strict regular-product inequality used at the
large-rare boundary. The natural reserve supplies the full product bound. -/
theorem slow_actual_rare_survivor_geometry
    (M U a : ℕ) (P E : Finset ℕ) (σ : ℝ) (z : ℕ → ℝ)
    (ap : 0 < a) (am : a ≤ M) (up : 0 < U) (sp : 0 < σ)
    (ps : P ⊆ (primesTo M).filter (fun p => U < p)) (es : E ⊆ P)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) :
    let h := slowActualProfile U a
    let c := slowActualLoad U z h
    let Q := (primesTo M).filter (fun p => U < p)
    let W := Q.filter (· ∣ a/h)
    let S := P.filter (· ∣ a/h)
    let G := P\E
    U^4200 ≤ (W\S).prod id →
    (W\S).prod id*S.prod id = a/h →
    2+2*σ < c+S.sum z →
    ¬((2+2*σ < c+S.sum z ∧
         ∃ p ∈ S, p ∈ E ∧ ∃ q ∈ S, q ∈ E ∧ p ≠ q) ∨
       ∃ D ⊆ S\E, ∃ p ∈ D, ∃ e ∈ E, e ∈ S\D ∧
         1+σ < c+D.sum z ∧ (D.prod id)^2 ≤ (M/h/U^4200)*p) →
    (E.filter (· ∣ a)).card ≤ 1 ∧
      (P.filter (· ∣ a)).prod id ≤ M/h/U^4200 ∧
      (∀ e ∈ E, e ∣ a → ∀ p ∈ G.filter (· ∣ a),
        (M/h/U^4200)*p < ((G.filter (· ∣ a)).prod id)^2) := by
  classical
  intro h c Q W S G reserve factor over clean
  have intoS (p : ℕ) (pe : p ∈ E) (pa : p ∣ a) : p ∈ S :=
    mem_filter.mpr ⟨es pe,(slow_actual_external_profile_dvd M U a p ap (ps (es pe))).mp pa⟩
  have single : (E.filter (· ∣ a)).card ≤ 1 := by
    apply card_le_one.mpr
    intro p pe q qe
    by_contra neq
    exact clean (Or.inl ⟨over,p,intoS p (mem_filter.mp pe).1 (mem_filter.mp pe).2,
      (mem_filter.mp pe).1,q,intoS q (mem_filter.mp qe).1 (mem_filter.mp qe).2,
      (mem_filter.mp qe).1,neq⟩)
  have same : P.filter (· ∣ a) = S := by
    ext p
    simp only [S,mem_filter]
    exact and_congr_right fun pp => slow_actual_external_profile_dvd M U a p ap (ps pp)
  have product : (P.filter (· ∣ a)).prod id ≤ M/h/U^4200 := by
    rw [same]
    apply (Nat.le_div_iff_mul_le (pow_pos up 4200)).mpr
    calc
      S.prod id*U^4200 ≤ S.prod id*(W\S).prod id := Nat.mul_le_mul_left _ reserve
      _ = a/h := by rw [mul_comm]; exact factor
      _ ≤ M/h := Nat.div_le_div_right am
  refine ⟨single,product,?_⟩
  intro e ee ea p pg
  let D := G.filter (· ∣ a)
  have ds : D ⊆ S\E := by
    intro q qd
    obtain ⟨qg,qa⟩ := mem_filter.mp qd
    obtain ⟨qp,qe⟩ := mem_sdiff.mp qg
    exact mem_sdiff.mpr ⟨mem_filter.mpr
      ⟨qp,(slow_actual_external_profile_dvd M U a q ap (ps qp)).mp qa⟩,qe⟩
  have eS : e ∈ S := intoS e ee ea
  have eNot : e ∉ D := by
    intro ed
    exact (mem_sdiff.mp (mem_filter.mp ed).1).2 ee
  have split : S = insert e D := by
    ext q
    constructor
    · intro qs
      by_cases qe : q ∈ E
      · have qa := (slow_actual_external_profile_dvd M U a q ap
          (ps (mem_filter.mp qs).1)).mpr (mem_filter.mp qs).2
        have eq := card_le_one.mp single q (mem_filter.mpr ⟨qe,qa⟩)
          e (mem_filter.mpr ⟨ee,ea⟩)
        exact mem_insert.mpr (Or.inl eq)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨(mem_filter.mp qs).1,qe⟩,
            (slow_actual_external_profile_dvd M U a q ap
              (ps (mem_filter.mp qs).1)).mpr (mem_filter.mp qs).2⟩))
    · intro qi
      rcases mem_insert.mp qi with rfl|qd
      · exact eS
      · exact (mem_sdiff.mp (ds qd)).1
  have load : S.sum z = z e+D.sum z := by rw [split,sum_insert eNot]
  have cap : z e ≤ 1 := (price e (mem_filter.mp (ps (es ee))).1).2
  have saturated : 1+σ < c+D.sum z := by linarith only [over,load,cap,sp]
  apply lt_of_not_ge
  intro geo
  exact clean (Or.inr ⟨D,ds,p,pg,e,ee,mem_sdiff.mpr ⟨eS,eNot⟩,saturated,geo⟩)

end
end Erdos708
