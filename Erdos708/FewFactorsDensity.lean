import Erdos708.Factors
import Erdos708.PrimeLog
import Erdos708.DenseSaturationMoments
import Erdos708.DivisorGrowth
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace Erdos708
open Finset Filter Real
open scoped Topology
noncomputable section

/-- The sum of multiplicity valuations is the rank of the prime factor list. -/
theorem prime_rank_sum (n : ℕ) :
    (∑ p∈n.primeFactors,n.factorization p)=n.primeFactorsList.length := by
  have eq : n.primeFactors=(n.primeFactorsList : Multiset ℕ).toFinset := by
    ext p
    simp [Nat.mem_primeFactors_iff_mem_primeFactorsList]
  rw [eq]
  simpa only [Multiset.coe_count,Multiset.coe_card,Nat.primeFactorsList_count_eq] using
    (Multiset.toFinset_sum_count_eq (n.primeFactorsList : Multiset ℕ))

/-- Divisor counts are bounded by two to the total prime-factor rank. -/
theorem divisor_card_le_rank (n : ℕ) (np : 0<n) :
    n.divisors.card≤2^n.primeFactorsList.length := by
  rw [Nat.card_divisors np.ne',← prime_rank_sum, ← prod_pow_eq_pow_sum]
  exact prod_le_prod' fun p _=>Nat.lt_two_pow_self (n.factorization p)

/-- A second-moment proof of fixed-rank sparsity, using the already
verified canonical arithmetic moments. The quantitative bound is uniform
in the rank parameter whenever the mean exceeds twice that rank. -/
theorem few_factors_second_moment (k M : ℕ) (mp : 0<M)
    (large : 2*(k:ℝ)≤∑ p∈primesTo M,1/(p:ℝ))
    (pos : 0<∑ p∈primesTo M,1/(p:ℝ)) :
    (fewFactors k M:ℝ)*(∑ p∈primesTo M,1/(p:ℝ))≤12*(M:ℝ) := by
  classical
  let P := primesTo M
  let V := window 0 M
  let X := saturationLoad P
  let S := ∑ p∈P,1/(p:ℝ)
  let F := (Icc 1 M).filter (fun a=>a.primeFactorsList.length≤k)
  have mr : (0:ℝ)<M := by exact_mod_cast mp
  have pc : ∀ p∈P,p.Prime := fun p hp=>(mem_filter.mp hp).2
  have card : V.card=M := by simp [V,window]
  have pv : P⊆V := by
    intro p hp
    exact mem_Ioc.mpr ⟨(pc p hp).pos,by have := mem_range.mp (mem_filter.mp hp).1; omega⟩
  have pcard : (P.card:ℝ)≤M := by exact_mod_cast (card_le_card pv).trans_eq card
  have first : S-(P.card:ℝ)/M≤(∑ b∈V,X b)/M := by
    have term (p : ℕ) (hp : p∈P) :
        1/(p:ℝ)-1/(M:ℝ)≤(∑ b∈V,if p∣b then (1:ℝ) else 0)/M := by
      rw [sum_boole]
      exact (canonical_multiple_density M p mp (pc p hp).pos).1
    have h := sum_le_sum term
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    unfold X saturationLoad
    rw [sum_comm]
    simpa only [S,div_eq_mul_inv,one_mul,sum_mul] using h
  have second : (∑ b∈V,(X b)^2)/M≤S+S^2 := by
    have h := canonical_saturation_second_moment M mp P ∅ (empty_subset _)
      (fun p hp=>(pc p hp).pos)
      (fun p hp q hq ne=>(Nat.coprime_primes (pc p hp) (pc q hq)).mpr ne)
      (fun p hp=>False.elim (not_mem_empty p hp))
    dsimp only at h
    simp only [sum_empty,zero_pow (by decide : (2:ℕ)≠0),sub_zero,sdiff_empty] at h
    exact h.trans (sub_le_self _ (sum_nonneg (fun p _=>sq_nonneg (1/(p:ℝ)))))
  have rank (b : ℕ) (hb : b∈F) : X b≤k := by
    have data := mem_filter.mp hb
    have bp : 0<b := (mem_Icc.mp data.1).1
    have sub : P.filter (·∣b)⊆b.primeFactorsList.toFinset := by
      intro p hp
      obtain ⟨h,dv⟩ := mem_filter.mp hp
      exact List.mem_toFinset.mpr ((Nat.mem_primeFactorsList_iff_dvd bp.ne' (pc p h)).mpr dv)
    have count := (card_le_card sub).trans ((List.toFinset_card_le b.primeFactorsList).trans data.2)
    unfold X saturationLoad
    rw [sum_boole]
    exact_mod_cast count
  have Fsub : F⊆V := by
    intro b hb
    have h := mem_Icc.mp (mem_filter.mp hb).1
    exact mem_Ioc.mpr ⟨by omega,by simpa using h.2⟩
  have variance : (∑ b∈V,(X b-S)^2)≤3*S*(M:ℝ) := by
    have eq : (∑ b∈V,(X b-S)^2)=
        (∑ b∈V,(X b)^2)-2*S*(∑ b∈V,X b)+(M:ℝ)*S^2 := by
      have pt (b : ℕ) : (X b-S)^2=(X b)^2-2*S*X b+S^2 := by ring
      simp_rw [pt]
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,card]
    rw [eq]
    have l := (le_div_iff₀ mr).mp first
    have u := (div_le_iff₀ mr).mp second
    have low : S*(M:ℝ)-(P.card:ℝ)≤∑ b∈V,X b := by
      rw [sub_mul,div_mul_cancel₀ _ mr.ne'] at l
      exact l
    have z := mul_le_mul_of_nonneg_left low (show 0≤2*S by dsimp [S]; positivity)
    have w := mul_le_mul_of_nonneg_left pcard (show 0≤2*S by dsimp [S]; positivity)
    linarith only [z,w,u]
  have point (b : ℕ) (hb : b∈F) : (S/2)^2≤(X b-S)^2 := by
    have sp : 0≤S/2 := by dsimp [S]; positivity
    have h : S/2≤S-X b := by change 2*(k:ℝ)≤S at large; linarith only [large,rank b hb]
    rw [show (X b-S)^2=(S-X b)^2 by ring]
    exact pow_le_pow_left₀ sp h 2
  have low : (F.card:ℝ)*(S/2)^2≤∑ b∈V,(X b-S)^2 := by
    calc
      _ = ∑ _b∈F,(S/2)^2 := by simp
      _ ≤ ∑ b∈F,(X b-S)^2 := sum_le_sum point
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg Fsub (fun b _ _=>sq_nonneg _)
  change 0<S at pos
  change (F.card:ℝ)*S≤12*(M:ℝ)
  by_contra! neg
  have strict := mul_lt_mul_of_pos_right neg pos
  nlinarith only [low.trans variance,strict]

/-- Lemma 3 of bounded-prime-factors: for each fixed rank and each
positive density tolerance, a single threshold works for all y. -/
theorem few_factors_sublinear (k : ℕ) (δ : ℝ) (dp : 0<δ) :
    ∀ᶠ M : ℕ in atTop, (fewFactors k M:ℝ)≤δ*(M:ℝ) := by
  let C := log (log (2:ℝ))+10/log 2
  let K := max (2*(k:ℝ)) (12/δ)
  have logt : Tendsto (fun M : ℕ=>log (log (M:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop (2:ℕ),logt.eventually_ge_atTop (K+C)] with M hm hM
  let S := ∑ p∈primesTo M,1/(p:ℝ)
  have band := (abs_le.mp (prime_reciprocal_band_estimate 2 M (by decide) hm)).1
  have nn : 0≤∑ p∈primesTo 2,1/(p:ℝ) :=
    sum_nonneg fun p _=>div_nonneg (by norm_num) (Nat.cast_nonneg p)
  have h : K≤S := by dsimp [C] at hM; dsimp [S]; linarith only [band,nn,hM]
  have sK : 2*(k:ℝ)≤S := (le_max_left _ _).trans h
  have sδ : 12/δ≤S := (le_max_right _ _).trans h
  have sp : 0<S := (by positivity : 0<12/δ).trans_le sδ
  have b := few_factors_second_moment k M (by omega) sK sp
  have productBound : (fewFactors k M:ℝ)*S≤(δ*(M:ℝ))*S := by
    calc
      _ ≤ 12*(M:ℝ) := b
      _ ≤ (δ*S)*(M:ℝ) := mul_le_mul_of_nonneg_right
        (by have z := (div_le_iff₀ dp).mp sδ; simpa [mul_comm] using z) (Nat.cast_nonneg _)
      _ = _ := by ring
  by_contra! neg
  exact (not_lt_of_ge productBound) (mul_lt_mul_of_pos_right neg sp)

end
end Erdos708
