import Erdos708.CappedActualHighRankCompressed

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §7: sum the actual overloaded high-full-rank rows in disjoint dyadic
strips, with their full source load. -/
theorem capped_actual_high_rank_dyadic_compressed (δ : ℝ) (dp : 0 < δ) (du : δ ≤ 1) :
    ∃ Cut K : ℝ, 0 < Cut ∧ 0 < K ∧
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      let B := cappedAdaptiveB M A
      let L := cappedAdaptiveRankConstant
      ∀ (s : ℕ) (T : Finset ℕ) (P : Finset (ℕ × ℕ)) (z : ℕ → ℝ),
      0 < B → 1 ≤ Real.log B →
      (∀ a ∈ P, a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2) →
      (∑ e ∈ P, 1/(cappedActualAtomValue e:ℝ)) ≤ 15*Real.log B →
      (∀ p ∈ primesTo M, 0 ≤ z p) →
      T ⊆ window 0 M →
      (∀ b ∈ T,
        let S := cappedActualExternalAtoms M U b
        let h := slowActualProfile U b
        S ⊆ P ∧ Cut*Real.log B ≤ S.card ∧ (S.card:ℝ) ≤ L*B ∧
        cappedActualLoad M z h < 1 ∧ 2+δ < cappedActualLoad M z b ∧
        cappedActualLoad M z b ≤ L*B) →
      (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
          max (cappedActualLoad M z b-1) 0) ≤ L*(A.card:ℝ)*B →
      (∑ b ∈ T, cappedActualLoad M z b) ≤ K*(A.card:ℝ)*(Real.log B/B^9) := by
  classical
  obtain ⟨Cut0,K0,cp,kp,strips⟩ := capped_actual_high_rank_strip_compressed δ dp du
  let L := cappedAdaptiveRankConstant
  have lp : 0 < L := div_pos (by norm_num) (Real.log_pos (by norm_num))
  have ln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c := (max 0 (Real.log L)+1)/Real.log 2+1
  have cpos : 0 < c := by positivity
  refine ⟨2*Cut0,L*K0*c,by positivity,by positivity,?_⟩
  filter_upwards [strips] with M strip
  intro A range lower U B _ s T P z Bp Blarge pool mass price src rows hinge
  let r (b : ℕ) := (cappedActualExternalAtoms M U b).card
  let idx (b : ℕ) := Nat.log 2 (r b)
  let bound := ⌊L*B⌋₊
  let I := (Finset.range (Nat.log 2 bound+1)).filter (fun i => Cut0*Real.log B ≤ ((2^i:ℕ):ℝ))
  have rank_pos (b : ℕ) (hb : b ∈ T) : 0 < r b := by
    have low : 0 < 2*Cut0*Real.log B := by positivity
    exact_mod_cast low.trans_le (rows b hb).2.1
  have lo (b : ℕ) (hb : b ∈ T) : 2^idx b ≤ r b := Nat.pow_log_le_self 2 (rank_pos b hb).ne'
  have hi (b : ℕ) : r b < 2*2^idx b := by
    simpa only [idx,pow_succ,mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (r b)
  have maps (b : ℕ) (hb : b ∈ T) : idx b ∈ I := by
    have ub : r b ≤ bound := Nat.le_floor (rows b hb).2.2.1
    have hiR : (r b:ℝ) < 2*((2^idx b:ℕ):ℝ) := by exact_mod_cast hi b
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ub)),
      by linarith [(rows b hb).2.1]⟩
  let W := cappedActualLoad M z
  have fiber (i : ℕ) (hiI : i ∈ I) :
      ∑ b ∈ T.filter (fun b => idx b = i), W b ≤ L*K0*(A.card:ℝ)/B^9 := by
    let T' := T.filter (fun b => idx b = i)
    apply (strip A range lower s (2^i) T' P z Bp Blarge (mem_filter.mp hiI).2
      pool mass price ((filter_subset _ _).trans src) ?_ hinge).2
    intro b hb
    obtain ⟨bt,bi⟩ := mem_filter.mp hb
    have rm := lo b bt
    have rM := hi b
    rw [bi] at rm rM
    obtain ⟨sp,_,maxr,hr,large,cost⟩ := rows b bt
    exact ⟨sp,rm,rM,maxr,hr,large,cost⟩
  have count : (I.card:ℝ) ≤ c*Real.log B := by
    have cl : (I.card:ℝ) ≤ (Nat.log 2 bound:ℝ)+1 := by
      exact_mod_cast (card_le_card (filter_subset _ _ : I ⊆ Finset.range (Nat.log 2 bound+1))).trans_eq
        (card_range _)
    have logb : (Nat.log 2 bound:ℝ)*Real.log 2 ≤ Real.log L+Real.log B ∨ bound = 0 := by
      by_cases nb : bound = 0
      · exact Or.inr nb
      · left
        have h : (2:ℝ)^Nat.log 2 bound ≤ (bound:ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 nb
        have hlog := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 bound)
          (h.trans (Nat.floor_le (mul_nonneg lp.le Bp.le)))
        rw [Real.log_pow,Real.log_mul lp.ne' Bp.ne'] at hlog
        exact hlog
    refine cl.trans ?_
    rcases logb with lg | zero
    · have h : (Nat.log 2 bound:ℝ)*Real.log 2 ≤
          (max 0 (Real.log L)+1)*Real.log B := by
        have one := mul_le_mul_of_nonneg_left Blarge (le_max_left 0 (Real.log L))
        linarith [le_max_right 0 (Real.log L),mul_add (Real.log B) (max 0 (Real.log L)) 1,
          mul_comm (max 0 (Real.log L)) (Real.log B)]
      have q := (le_div_iff₀ ln2).mpr h
      dsimp [c]
      rw [add_mul,one_mul,div_mul_eq_mul_div]
      linarith
    · rw [zero,Nat.log_zero_right,Nat.cast_zero,zero_add]
      exact Blarge.trans (le_mul_of_one_le_left (by linarith) (by dsimp [c]; linarith [show 0 ≤ (max 0 (Real.log L)+1)/Real.log 2 by positivity]))
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ _i ∈ I, L*K0*(A.card:ℝ)/B^9 := sum_le_sum fiber
    _ = (I.card:ℝ)*(L*K0*(A.card:ℝ)/B^9) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (c*Real.log B)*(L*K0*(A.card:ℝ)/B^9) := mul_le_mul_of_nonneg_right count (by positivity)
    _ = _ := by ring



/-- §7: the total full price of overloaded high-full-rank rows is
uniformly negligible after the dyadic aggregation. -/
theorem capped_actual_eventually_high_rank_price (δ ε : ℝ)
    (dp : 0 < δ) (du : δ ≤ 1) (ep : 0 < ε) :
    ∃ Cut : ℝ, 0 < Cut ∧
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      let B := cappedAdaptiveB M A
      let L := cappedAdaptiveRankConstant
      ∀ (s : ℕ) (T : Finset ℕ) (P : Finset (ℕ × ℕ)) (z : ℕ → ℝ),
      (∀ a ∈ P, a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2) →
      (∑ e ∈ P, 1/(cappedActualAtomValue e:ℝ)) ≤ 15*Real.log B →
      (∀ p ∈ primesTo M, 0 ≤ z p) →
      T ⊆ window 0 M →
      (∀ b ∈ T,
        let S := cappedActualExternalAtoms M U b
        let h := slowActualProfile U b
        S ⊆ P ∧ Cut*Real.log B ≤ S.card ∧ (S.card:ℝ) ≤ L*B ∧
        cappedActualLoad M z h < 1 ∧ 2+δ < cappedActualLoad M z b ∧
        cappedActualLoad M z b ≤ L*B) →
      (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
          max (cappedActualLoad M z b-1) 0) ≤ L*(A.card:ℝ)*B →
      (∑ b ∈ T, cappedActualLoad M z b) ≤ ε*(A.card:ℝ) := by
  obtain ⟨Cut,K,cp,kp,steps⟩ := capped_actual_high_rank_dyadic_compressed δ dp du
  refine ⟨Cut,cp,?_⟩
  have Lt : Tendsto (fun M : ℕ => Real.log (M:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have Dt := Real.tendsto_log_atTop.comp Lt
  filter_upwards [steps,Dt.eventually_ge_atTop (max (Real.exp 1) (K/ε))] with M step grows
  intro A scale fine U B L s T P z pool mass price source rows hinge
  have Db : Real.log (Real.log (M:ℝ)) ≤ B := le_max_right _ _
  have eb : Real.exp 1 ≤ B := (le_max_left _ _).trans (grows.trans Db)
  have bp : 0 < B := (Real.exp_pos _).trans_le eb
  have b1 : 1 ≤ B := by linarith [Real.add_one_le_exp 1]
  have ell : 1 ≤ Real.log B := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) eb
  have kb : K/ε ≤ B := (le_max_right _ _).trans (grows.trans Db)
  have ek : K/B ≤ ε := (div_le_iff₀ bp).mpr
    (by simpa only [mul_comm] using (div_le_iff₀ ep).mp kb)
  have estimate := step A scale fine s T P z bp ell pool mass price source rows hinge
  calc
    _ ≤ K*(A.card:ℝ)*(Real.log B/B^9) := estimate
    _ ≤ K*(A.card:ℝ)*(B/B^9) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos bp]) (by positivity))
      (by positivity)
    _ = (K/B^8)*(A.card:ℝ) := by field_simp [bp.ne']; ring
    _ ≤ (K/B)*(A.card:ℝ) := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left kp.le bp
        (by simpa only [pow_one] using (pow_le_pow_right₀ b1 (by decide : 1 ≤ 8)))) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right ek (Nat.cast_nonneg _)



end
end Erdos708
