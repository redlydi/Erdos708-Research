import Erdos708.CappedAdaptiveLowRankCredit
import Erdos708.CappedAdaptiveLowSecondMoment
import Erdos708.CappedAdaptiveUnsaturatedOrder
import Erdos708.CappedAdaptiveSignificantMass
import Erdos708.CappedActualSignificantReduction

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §7 third exclusion: the full capped source price of retained
overloaded unsaturated rows with bounded logarithmic actual total
exterior rank is eventually at most ε times the source size. -/
theorem capped_actual_adaptive_low_total_rank_exclusion
    (δ ε D : ℝ) (dp : 0<δ) (ep : 0<ε) (Dn : 0≤D) :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
      0≤objective A (window s M) (cappedActualLoad M z) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      let R₀ := max 60 (2*(D+1)/δ)
      R₀^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      let ell := cappedAdaptiveEll M A
      ∀ (r : ℕ) (T : Finset ℕ), T⊆A → 0<r → (r:ℝ)≤D*log ell →
      (∀ b∈T,
        let h := slowActualProfile U b
        (M:ℝ)^(1/5:ℝ)≤(M:ℝ)/h ∧ (cappedActualExternalAtoms M U b).card≤r ∧
        cappedActualLoad M z h<1 ∧ 2+δ<cappedActualLoad M z b) →
      (∑ b∈T,cappedActualLoad M z b)≤ε*(A.card:ℝ) := by
  obtain ⟨B,B0,budget⟩ := capped_actual_adaptive_low_second_moment D Dn
  obtain ⟨Ch,hp,hinge⟩ := capped_actual_adaptive_unsaturated_order
  let σ := δ/4
  have sp : 0<σ := by dsimp [σ]; positivity
  let α := D*log 2+3
  have αn : 0≤α := by
    have l2 := log_nonneg (by norm_num : (1:ℝ)≤2)
    dsimp [α]; positivity
  let k := α+4
  have kn : 0≤k := by dsimp [k]; positivity
  let Pcoef := (B/(1/4:ℝ)^2)*((1+σ)/σ)*Ch
  have Ppos : 0<Pcoef := by dsimp [Pcoef]; positivity
  let ε₀ := ε/((D+1)*Pcoef)
  have e0p : 0<ε₀ := by dsimp [ε₀]; positivity
  filter_upwards [budget,hinge,capped_actual_adaptive_low_rank_credit D k ε₀ Dn kn e0p,
    capped_actual_adaptive_significant_source_reduction δ D dp Dn,
    capped_actual_adaptive_significant_pool_mass,capped_low_rank_room_eventually D Dn,
    capped_actual_adaptive_bank_geometry,capped_actual_adaptive_lower_scales 1 le_rfl]
    with M second paid assign news mass room geom lowerSc
  intro s A z src ne pr good high R₀ lower U ell r T TS rp rb inputs
  let κ := cappedAdaptiveKappa M A
  let P := cappedSourceSignificantPool M U κ z
  let v := cappedActualAtomValue
  let X := cappedActualLoad M z
  let K := B*ell^α
  let n : ℝ := A.card
  have n0 : 0≤n := Nat.cast_nonneg _
  have low60 : (60:ℝ)^2*(log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A := by
    have c := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤60) (show (60:ℝ)≤R₀ from le_max_left _ _) 2
    exact (mul_le_mul_of_nonneg_right c (sq_nonneg _)).trans lower
  have low1 : (log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A := by
    nlinarith only [low60,sq_nonneg (log (log (log (M:ℝ))))]
  have e21 : 21≤ell := (geom A high low1 (cappedAdaptivePZero M A) le_rfl).2.2.1
  have e1 : 1≤ell := (by norm_num : (1:ℝ)≤21).trans e21
  have ellp : 0<ell := zero_lt_one.trans_le e1
  have newsLow : (max 1 (2*(D+1)/δ))^2*(log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A := by
    have le : max 1 (2*(D+1)/δ)≤R₀ := max_le
      ((by norm_num : (1:ℝ)≤60).trans (le_max_left _ _)) (le_max_right _ _)
    have c := pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) le 2
    exact (mul_le_mul_of_nonneg_right c (sq_nonneg _)).trans lower
  obtain ⟨f1,ql,_⟩ := lowerSc A (by simpa only [one_pow,one_mul] using low1)
  have κp : 0<κ := one_div_pos.mpr (mul_pos ellp (zero_lt_one.trans_le f1))
  have invκ : 1/κ≤ell^2 := by
    apply (div_le_iff₀ κp).mpr
    exact ((div_le_iff₀ (sq_pos_of_pos ellp)).mp ql).trans_eq (mul_comm _ _)
  have μ : (∑ a∈P, (1:ℝ)/(v a:ℕ)) ≤ log 8+2*log ell+10/log 2+2 :=
    mass s A z src ne pr good high low60
  have prP (a : ℕ×ℕ) (ap : a∈P) : a.1.Prime ∧ U<a.1 ∧ 0<a.2 := by
    obtain ⟨pM,out,pos,_⟩ := (capped_source_external_pool_mem M U a).mp (mem_filter.mp ap).1
    exact ⟨(mem_filter.mp pM).2,out,pos⟩
  have rlin : (r:ℝ)≤D*ell := rb.trans (mul_le_mul_of_nonneg_left (log_le_self ellp.le) Dn)
  have rows (b : ℕ) (hb : b∈T) :
      2+2*σ < cappedActualLoad M z (slowActualProfile U b)+
        (cappedActualSignificantAtoms M U b κ z).sum (cappedActualAtomPrice z) ∧
      X b≤1+D*ell := by
    obtain ⟨_,r0,un,ol⟩ := inputs b hb
    have hi := news A high newsLow b z (src (TS hb))
      ((Nat.cast_le.mpr r0).trans rlin) un ol
    simpa only [show 2*σ=δ/2 by dsimp [σ]; ring] using hi.2
  have srcT := TS.trans src
  have ro := room A high r rp rb
  have count := assign A high low1 s r r T z σ K sp (by dsimp [K]; positivity) rp
    (fun p pp => (pr p pp).1) srcT rb
    (by
      have den : (0:ℝ)<60*(r:ℝ) := by positivity
      have great := (le_div_iff₀ den).mp ro
      apply (le_div_iff₀ (show 0<30*(r:ℝ) by positivity)).mpr
      linarith only [great])
    (by
      intro b bt
      obtain ⟨hm,r0,un,_⟩ := inputs b bt
      exact ⟨hm,r0,(card_le_card (filter_subset _ _)).trans r0,un,(rows b bt).1⟩)
    (fun h q F hp qp sm hm fam => second A high low1 s h r q P F hp rp rb qp prP sm hm μ fam)
  let J := ∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b)<1),
    max (X b-1) 0
  have Jle : J≤Ch*n*ell := paid s A z src ne pr good high low1
  have step : (T.card:ℝ)≤ε₀*Pcoef*n/ell := calc
    _ ≤ (ε₀*ell^(-k)*(K/(1/4:ℝ)^2)*((1+σ)/σ)/κ)*J := count
    _ ≤ (ε₀*ell^(-k)*(K/(1/4:ℝ)^2)*((1+σ)/σ)/κ)*(Ch*n*ell) :=
      mul_le_mul_of_nonneg_left Jle (by dsimp [K]; positivity)
    _ ≤ (ε₀*ell^(-k)*(K/(1/4:ℝ)^2)*((1+σ)/σ))*ell^2*(Ch*n*ell) := by
      rw [div_eq_mul_inv,← one_div]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left invκ (by dsimp [K]; positivity)) (by positivity)
    _ = ε₀*Pcoef*n/ell := by
      have h : ell^(-k)*ell^α*(ell^3) = 1/ell := by
        rw [← rpow_add ellp, ← rpow_natCast, ← rpow_add ellp,
          show -k+α+(3:ℕ) = -(1:ℝ) by push_cast; dsimp [k]; ring, rpow_neg_one]
        rw [one_div]
      calc
        _ = ε₀*Pcoef*n*(ell^(-k)*ell^α*ell^3) := by dsimp [Pcoef,K]; ring
        _ = _ := by rw [h]; ring
  calc
    _ ≤ ∑ _b∈T, (D+1)*ell := sum_le_sum (fun b bt => (rows b bt).2.trans
      (by nlinarith only [e1]))
    _ = ((D+1)*ell)*(T.card:ℝ) := by simp [mul_comm]
    _ ≤ ((D+1)*ell)*(ε₀*Pcoef*n/ell) := mul_le_mul_of_nonneg_left step (by positivity)
    _ = ε*(A.card:ℝ) := by dsimp [ε₀,n]; field_simp [ellp.ne',Ppos.ne',show D+1≠0 by positivity]; ring

end
end Erdos708
