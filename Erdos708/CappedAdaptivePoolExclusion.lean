import Erdos708.CappedActualPoolHinge
import Erdos708.CappedActualPoolNormalized
import Erdos708.CappedAdaptivePoolMain
import Erdos708.CappedAdaptivePoolA0
import Erdos708.CappedAdaptiveBankGeometry

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- Predecessor (10): a pool of significant exterior primes below
the actual cutoff cannot have the forbidden mass, given the source
upper bound (5) for the actual target hinge. -/
theorem capped_actual_small_significant_prime_pool (C : ℝ) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      A.Nonempty →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (60:ℝ)^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s : ℕ) (z : ℕ→ℝ) (P : Finset ℕ),
      (∀ p ∈ primesTo M, 0≤z p) →
      (∀ p ∈ P, p∈primesTo M ∧ cappedAdaptiveU M A<p ∧
        (p:ℝ)≤cappedAdaptivePZero M A ∧ cappedAdaptiveKappa M A≤z p) →
      (∑ b ∈ window s M, max (cappedActualLoad M z b-1) 0) ≤
        C*(A.card:ℝ)*cappedAdaptiveB M A →
      let k := ⌈2/cappedAdaptiveKappa M A⌉₊
      reciprocalMass P <
        max (exp (-cappedAdaptiveT M A/(4*(k:ℝ)))) ((k:ℝ)^3/(cappedAdaptiveU M A:ℝ)) := by
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  filter_upwards [eventually_ge_atTop (2:ℕ),dt.eventually_ge_atTop (max 20 (4*C+1)),
    capped_actual_adaptive_lower_scales 60 (by norm_num),
    capped_eventual_prime_pool_speed 60 (by norm_num),capped_actual_adaptive_bank_geometry,
    capped_eventual_prime_pool_a0 (1/32) (by norm_num),capped_eventual_prime_pool_product_exponent,
    capped_prime_pool_adaptive_main_dominates,capped_actual_adaptive_profile_separation 1 (by norm_num)]
    with M hm dlarge scales speed geom a0budget pcap main sep
  intro A hA high low s z P price dat budget k
  let t := cappedAdaptiveT M A
  let U := cappedAdaptiveU M A
  let B := cappedAdaptiveB M A
  let ell := cappedAdaptiveEll M A
  let κ := cappedAdaptiveKappa M A
  let P0 := cappedAdaptivePZero M A
  let a := max (exp (-t/(4*(k:ℝ)))) ((k:ℝ)^3/U)
  let X := (M:ℝ)^(3/5:ℝ)
  let I := window s M
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have f60 : 60≤cappedAdaptiveF M A := (scales A low).1
  have ell60 : 60≤ell := f60.trans (min_le_left _ _)
  have ellp : 0<ell := (by norm_num : (0:ℝ)<60).trans_le ell60
  have fp : 0<cappedAdaptiveF M A := (by norm_num : (0:ℝ)<60).trans_le f60
  have κp : 0<κ := div_pos zero_lt_one (mul_pos ellp fp)
  have kl : κ≤1/5 := one_div_le_one_div_of_le (by norm_num)
    (by nlinarith only [mul_le_mul ell60 f60 (by norm_num : (0:ℝ)≤60) ellp.le] :
       (5:ℝ)≤ell*cappedAdaptiveF M A)
  have ceil : 2/κ≤(k:ℝ) := Nat.le_ceil _
  have rank : 2≤(k:ℝ)*κ := (div_le_iff₀ κp).mp ceil
  have k4 : 4≤k := by
    have d : (4:ℝ)≤2/κ := (le_div_iff₀ κp).mpr (by linarith only [kl])
    exact_mod_cast d.trans ceil
  have ap : 0<a := (exp_pos _).trans_le (le_max_left _ _)
  have Tlow : (log (log (log (M:ℝ))))^2≤t := by
    nlinarith only [low,sq_nonneg (log (log (log (M:ℝ))))]
  have low24 : (24:ℝ)^2*(log (log (log (M:ℝ))))^2≤t := by
    nlinarith only [low,sq_nonneg (log (log (log (M:ℝ))))]
  have dB : max 20 (4*C+1)≤B := dlarge.trans (le_max_right _ _)
  have B1 : 1≤B := (show (1:ℝ)≤20 by norm_num).trans ((le_max_left _ _).trans dB)
  have Bp : 0<B := zero_lt_one.trans_le B1
  have a32 : a≤1/32 := by
    have b : B*a≤1/32 := a0budget A low24 high
    exact (by simpa only [one_mul] using mul_le_mul_of_nonneg_right B1 ap.le : a≤B*a).trans b
  have P01 : 1<P0 := (sep A high Tlow).2.1
  have hu : 0<U := by
    have h := (geom A high Tlow P0 le_rfl).1
    omega
  have hp (p : ℕ) (pp : p∈P) : p.Prime ∧ U<p :=
    ⟨(mem_filter.mp (dat p pp).1).2,(dat p pp).2.1⟩
  have cap : ∀ j ∈ ({k,k+1}:Finset ℕ), ∀ D ∈ P.powersetCard j, ((D.prod id:ℕ):ℝ)≤X := by
    intro j jm D dm
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp dm
    have jle : j≤k+1 := by simp at jm; rcases jm with a|a <;> omega
    calc
      _ = ∏ p ∈ D, (p:ℝ) := Nat.cast_prod _ _
      _ ≤ ∏ _p ∈ D, P0 := prod_le_prod (fun p _ => Nat.cast_nonneg _)
        (fun p pp => (dat p (sub pp)).2.2.1)
      _ = P0^j := by simp [sz]
      _ ≤ P0^(k+1) := pow_le_pow_right₀ P01.le jle
      _ ≤ X := pcap A Tlow
  change reciprocalMass P<a
  by_contra! hmass
  obtain ⟨Q,QS,_,_,rankCount⟩ :=
    capped_prime_pool_slice_positive_rank P s M U k a X hu k4 (le_max_right _ _) a32 hp hmass
      (rpow_nonneg mr.le _) cap
  have hinge := capped_prime_pool_hinge_lower M s k Q z κ κp.le
    (kl.trans (by norm_num)) rank (fun p pp => (dat p (QS pp)).1)
    price (fun p pp => (dat p (QS pp)).2.2.2)
  have below := main A high low a (le_max_left _ _)
  have lowerH := below.trans (rankCount.trans (hinge.trans budget))
  have bt : 4*C<B := lt_of_lt_of_le (by linarith : 4*C<4*C+1) ((le_max_right _ _).trans dB)
  have speed' := (speed A low).2.2.1
  have k1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
  have t4 : 4*ell≤t := by
    change 60*((k:ℝ)*ell) ≤ 3*t at speed'
    have h := mul_le_mul_of_nonneg_right k1 ellp.le
    rw [one_mul] at h
    linarith only [speed',h,ellp]
  have np : (0:ℝ)<A.card := Nat.cast_pos.mpr (card_pos.mpr hA)
  have rel : (M:ℝ)*exp (-t)=(A.card:ℝ) := by
    change (M:ℝ)*exp (-log ((M:ℝ)/A.card))=_
    rw [exp_neg,exp_log (div_pos mr np),inv_div]
    field_simp [mr.ne']
  have key : B^2*exp (-t)≤exp (-t/2) := calc
    _ = exp (2*ell-t) := by
      rw [sub_eq_add_neg,exp_add, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,
        exp_nat_mul,show exp ell=B from exp_log Bp]
    _ ≤ _ := exp_le_exp.mpr (by linarith only [t4])
  have key' := mul_le_mul_of_nonneg_left key mr.le
  rw [show (M:ℝ)*(B^2*exp (-t))=B^2*((M:ℝ)*exp (-t)) by ring,rel] at key'
  have strict : C*(A.card:ℝ)*B < (1/4)*(B^2*(A.card:ℝ)) := by
    have p := mul_lt_mul_of_pos_right bt (mul_pos np Bp)
    nlinarith only [p]
  have impossible := strict.trans_le (mul_le_mul_of_nonneg_left key' (by norm_num : (0:ℝ)≤1/4))
  exact (not_lt_of_ge lowerH) impossible

/-- The actual significant first-power pool below (P_0) satisfies
(10) and the uniform reciprocal-mass consequence used in (11). The
only hinge bound used is the checked source estimate (5). -/
theorem capped_actual_adaptive_small_prime_exclusion (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p ∈ primesTo M, 0≤z p ∧ z p≤1) →
      0≤objective A (window s M) (cappedActualLoad M z) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (60:ℝ)^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let B := cappedAdaptiveB M A
      let U := cappedAdaptiveU M A
      let κ := cappedAdaptiveKappa M A
      let k := ⌈2/κ⌉₊
      let P := (primesTo M).filter (fun p => U<p ∧ (p:ℝ)≤cappedAdaptivePZero M A ∧ κ<z p)
      reciprocalMass P < 2*max
        (exp (-cappedAdaptiveT M A/(4*(k:ℝ)))) ((k:ℝ)^3/U) ∧
      B*reciprocalMass P≤ε := by
  let C := cappedAdaptiveRankConstant
  have dt : Tendsto (fun M : ℕ => log (log (M:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [capped_actual_adaptive_source_exceptions 1 zero_lt_one,
    capped_actual_small_significant_prime_pool C,capped_eventual_prime_pool_a0 ε ep,
    dt.eventually_ge_atTop (1:ℝ)] with M budget pool a0 d1
  intro s A z src ne pr good high low B U κ k P
  let a := max (exp (-cappedAdaptiveT M A/(4*(k:ℝ)))) ((k:ℝ)^3/U)
  have low24 : (24:ℝ)^2*(log (log (log (M:ℝ))))^2≤cappedAdaptiveT M A := by
    nlinarith only [low,sq_nonneg (log (log (log (M:ℝ))))]
  have dat (p : ℕ) (pp : p∈P) :
      p∈primesTo M ∧ U<p ∧ (p:ℝ)≤cappedAdaptivePZero M A ∧ κ≤z p := by
    obtain ⟨pM,hU,hP,hz⟩ := mem_filter.mp pp
    exact ⟨pM,hU,hP,hz.le⟩
  have hinge := (budget s A z src ne pr high).2.2.2 good
  have gap : reciprocalMass P<a :=
    pool A ne high low s z P (fun p hp => (pr p hp).1) dat hinge
  have ap : 0<a := (exp_pos _).trans_le (le_max_left _ _)
  have Bp : 0≤B := zero_le_one.trans (d1.trans (le_max_right _ _))
  exact ⟨gap.trans (by linarith only [ap]),
    (mul_le_mul_of_nonneg_left gap.le Bp).trans (a0 A low24 high)⟩

end
end Erdos708
