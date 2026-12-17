import Erdos708.CappedActualHighRankStrip

namespace Erdos708
open Finset Filter

/-- §7 fixed high full-rank strip after the original factorial gain. A
single universal pool controls both masses; the retained rank and hinge
budgets are explicit, as is the reciprocal-mass bound on that pool. -/
theorem capped_actual_high_rank_strip_compressed (δ : ℝ) (dp : 0 < δ) (du : δ ≤ 1) :
    ∃ Cut K : ℝ, 0 < Cut ∧ 0 < K ∧
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      let B := cappedAdaptiveB M A
      let L := cappedAdaptiveRankConstant
      ∀ (s m : ℕ) (T : Finset ℕ) (P : Finset (ℕ × ℕ)) (z : ℕ → ℝ),
      0 < B → 1 ≤ Real.log B → Cut*Real.log B ≤ m →
      (∀ a ∈ P, a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2) →
      (∑ e ∈ P, 1/(cappedActualAtomValue e:ℝ)) ≤ 15*Real.log B →
      (∀ p ∈ primesTo M, 0 ≤ z p) →
      T ⊆ window 0 M →
      (∀ b ∈ T,
        let S := cappedActualExternalAtoms M U b
        let h := slowActualProfile U b
        S ⊆ P ∧ m ≤ S.card ∧ S.card < 2*m ∧ (S.card:ℝ) ≤ L*B ∧
        cappedActualLoad M z h < 1 ∧ 2+δ < cappedActualLoad M z b ∧
        cappedActualLoad M z b ≤ L*B) →
      (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
          max (cappedActualLoad M z b-1) 0) ≤ L*(A.card:ℝ)*B →
      (T.card:ℝ) ≤ K*(A.card:ℝ)/B^10 ∧
      (∑ b ∈ T, cappedActualLoad M z b) ≤ (L*K)*(A.card:ℝ)/B^9 := by
  classical
  let η := δ/64
  have ep : 0 < η := by positivity
  obtain ⟨Cut0,cutp,cut⟩ := slow_rank_cutoff η 15 ep (by norm_num)
  let Cut := max Cut0 (4200/η)
  have cutp' : 0 < Cut := cutp.trans_le (le_max_left _ _)
  let C := 72*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
  let L := cappedAdaptiveRankConstant
  have Lp : 0 < L := by
    exact div_pos (by norm_num) (Real.log_pos (by norm_num))
  let σ := δ/4
  have σp : 0 < σ := by positivity
  let K := (C*C/(1/4:ℝ)^2)*((1+σ)/σ)*(64*L/δ)*L
  refine ⟨Cut,K,cutp',by positivity,?_⟩
  filter_upwards [capped_actual_high_rank_strip_credit] with M transfer
  intro A range lower U B _ s m T P z Bp Blarge high legitimate mass price source rows hinge
  let μ := ∑ e ∈ P, 1/(cappedActualAtomValue e:ℝ)
  let j := ⌊η*m/2⌋₊
  let k := ⌊η*m⌋₊
  let θ := δ/(64*L*B)
  have θp : 0 < θ := by positivity
  have mn : 0 ≤ μ := sum_nonneg (fun _ _ => by positivity)
  have cutHi : Cut0*Real.log B ≤ m :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)).trans high
  obtain ⟨jk,_,gain⟩ := cut B μ m Bp Blarge mn mass cutHi
  have big : (4200:ℝ) ≤ η*m := by
    have low : 4200/η ≤ (m:ℝ) :=
      (le_max_right Cut0 _).trans ((le_mul_of_one_le_right cutp'.le Blarge).trans high)
    exact (div_le_iff₀ ep).mp low |>.trans_eq (mul_comm _ _)
  have kDepth : 4200 ≤ k := Nat.le_floor (by norm_num; exact big)
  let H := ∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
    max (cappedActualLoad M z b-1) 0
  have H0 : 0 ≤ H := sum_nonneg (fun _ _ => le_max_right _ _)
  have hprice (b : ℕ) (hb : b ∈ T) :
      cappedActualLoad M z (slowActualProfile U b)+(cappedActualExternalAtoms M U b).sum (cappedActualAtomPrice z)
        = cappedActualLoad M z b := by
    have up := (mem_Ioc.mp (source hb)).1
    have pro := slowActualProfile_spec U b up
    have sets : cappedActualSmallAtoms M U b = cappedActualAtoms M (slowActualProfile U b) := by
      ext a
      rw [cappedActualSmallAtoms,mem_filter,mem_cappedActualAtoms,mem_cappedActualAtoms]
      have hd := pro.2.1
      have hp := pro.1
      have bp' := (Nat.div_pos (Nat.le_of_dvd up hd) hp).ne'
      have valuation (p : ℕ) (pu : p ∈ primesTo U) :
          b.factorization p = (slowActualProfile U b).factorization p := by
        have zero := Nat.factorization_eq_zero_of_not_dvd (pro.2.2.2 p pu)
        have eq := Nat.factorization_mul bp' hp.ne'
        rw [Nat.div_mul_cancel hd] at eq
        rw [eq,Finsupp.add_apply,zero,zero_add]
      constructor
      · rintro ⟨⟨pm,jp,eq⟩,le⟩
        have pu := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),(mem_filter.mp pm).2⟩
        exact ⟨pm,jp,(valuation a.1 pu).symm.trans eq⟩
      · rintro ⟨pm,jp,eq⟩
        have pp := (mem_filter.mp pm).2
        have pd := (pp.dvd_iff_one_le_factorization hp.ne').mpr (by omega)
        have pu := pro.2.2.1 _ pp pd
        exact ⟨⟨pm,jp,(valuation a.1 pu).trans eq⟩,
          Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp pu).1)⟩
    rw [capped_actual_small_external_load M U b z,sets,capped_actual_atom_load]
  have estimate := transfer A range lower s (2*m) k j T P P z δ θ dp du θp kDepth
    (by omega) price legitimate source (by
      intro b hb
      obtain ⟨shape,lo,hi,rank,unsat,over,_⟩ := rows b hb
      refine ⟨shape,fun a ha _ => shape ha,hi.le,unsat,?_,?_,?_⟩
      · rwa [hprice b hb]
      · exact (Nat.floor_le (by positivity : 0 ≤ η*m)).trans
            (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr lo) ep.le)
      · intro B' sub
        let F := B'.filter (fun a => cappedActualAtomPrice z a < θ)
        change F.sum (cappedActualAtomPrice z) ≤ _
        have fc : (F.card:ℝ) ≤ L*B :=
          (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans sub))).trans rank
        calc
          _ ≤ ∑ _a ∈ F, θ := sum_le_sum (fun a ha => (mem_filter.mp ha).2.le)
          _ = θ*F.card := by rw [sum_const,nsmul_eq_mul,mul_comm]
          _ ≤ θ*(L*B) := mul_le_mul_of_nonneg_left fc θp.le
          _ = _ := by dsimp [θ]; field_simp [Lp.ne',Bp.ne']; ring) 
  have gain' : ((2:ℝ)^(2*m)*Real.exp μ)*(μ^j/(j.factorial:ℝ)) ≤ 1/B^12 := by
    have fp : (0:ℝ) < j.factorial := by positivity
    have bp12 : 0 < B^12 := by positivity
    apply (le_div_iff₀ bp12).mpr
    calc
      _ = (((2:ℝ)^(2*m)*Real.exp μ*B^12*μ^j)/(j.factorial:ℝ)) := by ring
      _ ≤ _ := (div_le_iff₀ fp).mpr (by simpa using gain)
  have Hle : H ≤ L*(A.card:ℝ)*B := hinge
  have card : (T.card:ℝ) ≤ K*(A.card:ℝ)/B^10 := by
    refine estimate.trans ?_
    change ((C*(μ^j/(j.factorial:ℝ)))*
      (C*(2:ℝ)^(2*m)*Real.exp μ/(1/4:ℝ)^2)*((1+σ)/σ)/θ)*H ≤ _
    calc
      _ = (C*C/(1/4:ℝ)^2)*((1+σ)/σ)/θ *
          (((2:ℝ)^(2*m)*Real.exp μ)*(μ^j/(j.factorial:ℝ))) * H := by ring
      _ ≤ (C*C/(1/4:ℝ)^2)*((1+σ)/σ)/θ * (1/B^12) * (L*(A.card:ℝ)*B) :=
        mul_le_mul (mul_le_mul_of_nonneg_left gain' (by positivity)) Hle H0 (by positivity)
      _ = _ := by dsimp [K,θ]; field_simp [Bp.ne',dp.ne'] ; ring
  refine ⟨card,?_⟩
  calc
    _ ≤ ∑ _b ∈ T, L*B := sum_le_sum (fun b hb => (rows b hb).2.2.2.2.2.2)
    _ = (T.card:ℝ)*(L*B) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (K*(A.card:ℝ)/B^10)*(L*B) := mul_le_mul_of_nonneg_right card (by positivity)
    _ = _ := by field_simp [Bp.ne'] ; ring

end Erdos708
