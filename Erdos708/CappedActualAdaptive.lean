import Erdos708.CappedActualAtoms
import Erdos708.WeightedExponential
import Erdos708.ProfileGrowth
import Erdos708.FewFactorsDensity
import Mathlib.Data.Complex.ExponentialBounds

namespace Erdos708
open Finset Filter Real
open scoped Topology
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-capped-prime-power-atoms.md`,
§3, lines 43–85, especially (4)–(5) and the two source deletions.
The cutoff is the floor of the report's real U; hence its prime set is
exactly the set of prime bases at most that real cutoff. The entire
smooth part includes all valuations. No source square exception, external
valuation bound, target deletion, or assumed payment budget is used.

Implementation detail for the written Rankin step: apply its positive
divisor expansion directly to the full smooth part on source rows, using
the existing smooth-part moment. This avoids a separate sum over smooth
labels and gives a bounded normalized moment in the 1/V branch. The report's
reciprocal-label bound is not separately established here. The 2/5 branch uses the
same positive expansion and the checked Euler subpower estimate at
sigma=3/5, B=2. Its 1/100 subpower allowance leaves the required gap between
8/25 and 3/10. These are the two Rankin choices of the written proof.

Candidates pending parent-owned GitHub CI compilation and foundational
audit. The capped upper strip is not concluded. Both open research
problems remain open; the integer-uniform endpoint is outside this file.
-/

def cappedAdaptiveT (M : ℕ) (A : Finset ℕ) : ℝ := log ((M:ℝ)/A.card)

def cappedAdaptiveB (M : ℕ) (A : Finset ℕ) : ℝ :=
  max (cappedAdaptiveT M A) (log (log (M:ℝ)))

def cappedAdaptiveEll (M : ℕ) (A : Finset ℕ) : ℝ := log (cappedAdaptiveB M A)

def cappedAdaptiveF (M : ℕ) (A : Finset ℕ) : ℝ :=
  min (cappedAdaptiveEll M A)
    (sqrt (cappedAdaptiveT M A/(cappedAdaptiveEll M A)^2))

def cappedAdaptiveKappa (M : ℕ) (A : Finset ℕ) : ℝ :=
  1/(cappedAdaptiveEll M A*cappedAdaptiveF M A)

def cappedAdaptiveLambda (M : ℕ) (A : Finset ℕ) : ℝ := 1/cappedAdaptiveB M A

def cappedAdaptiveV (M : ℕ) (A : Finset ℕ) : ℝ :=
  max (2*log (log (M:ℝ)))
    (log (M:ℝ)/((cappedAdaptiveB M A)^2*log (cappedAdaptiveB M A)))

def cappedAdaptiveU (M : ℕ) (A : Finset ℕ) : ℕ :=
  ⌊exp (cappedAdaptiveV M A)⌋₊

def cappedAdaptivePZero (M : ℕ) (A : Finset ℕ) : ℝ :=
  (M:ℝ)^(cappedAdaptiveKappa M A/4)

def cappedAdaptiveHStar (M : ℕ) (A : Finset ℕ) : ℝ :=
  (exp (cappedAdaptiveV M A))^(200*cappedAdaptiveEll M A)

/-- Flooring represents exactly the report's real prime cutoff. -/
theorem capped_actual_adaptive_prime_cutoff (M p : ℕ) (A : Finset ℕ) :
    p ∈ primesTo (cappedAdaptiveU M A) ↔
      p.Prime ∧ (p:ℝ) ≤ exp (cappedAdaptiveV M A) := by
  simp only [primesTo,mem_filter,mem_range,Nat.lt_succ_iff,cappedAdaptiveU,
    Nat.le_floor_iff (exp_pos _).le,and_comm]

def cappedAdaptiveSmoothPart (U a : ℕ) : ℕ :=
  ∏ p ∈ primesTo U, p^a.factorization p

/-- On the source this is the usual total prime-factor multiplicity. -/
def cappedAdaptiveOmega (M a : ℕ) : ℝ :=
  ∑ p ∈ primesTo M, (a.factorization p:ℝ)

/-- On the original source, Omega is exactly the ordinary multiplicity
rank, including repeated prime factors. -/
theorem capped_actual_adaptive_omega_eq (M a : ℕ) (ha : a ∈ window 0 M) :
    cappedAdaptiveOmega M a=(a.primeFactorsList.length:ℝ) := by
  have ap := (mem_Ioc.mp ha).1
  have am : a ≤ M := by simpa only [zero_add] using (mem_Ioc.mp ha).2
  have sub : a.primeFactors ⊆ primesTo M := by
    intro p hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_of_dvd ap pd).trans am)),pp⟩
  rw [cappedAdaptiveOmega,← prime_rank_sum a,Nat.cast_sum]
  symm
  apply sum_subset sub
  intro p pm outside
  have nd : ¬p ∣ a := fun pd => outside
    (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp pm).2,pd,ap.ne'⟩)
  simp only [Nat.factorization_eq_zero_of_not_dvd nd,Nat.cast_zero]

private def cappedAdaptiveMomentConstant : ℝ :=
  (1+log 4/log 2-log (log 2))/2+6/log 2

/-- The absolute C in the report's high-multiplicity source deletion. -/
def cappedAdaptiveRankConstant : ℝ := 8/log (3/2)

private theorem adaptive_source_price (M a : ℕ) (z : ℕ → ℝ)
    (ha : a ∈ window 0 M)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) :
    0 ≤ cappedActualLoad M z a ∧
      cappedActualLoad M z a ≤ cappedAdaptiveOmega M a ∧
      cappedAdaptiveOmega M a ≤ log (M:ℝ)/log 2 := by
  classical
  have ap := (mem_Ioc.mp ha).1
  have am : a ≤ M := by simpa only [zero_add] using (mem_Ioc.mp ha).2
  have sub : a.primeFactors ⊆ primesTo M := by
    intro p hp
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_of_dvd ap pd).trans am)),pp⟩
  have product : (∏ p ∈ primesTo M, p^a.factorization p)=a := by
    refine Eq.trans ?_ (Nat.factorization_prod_pow_eq_self ap.ne')
    symm
    apply prod_subset sub
    intro p pm outside
    have nd : ¬p ∣ a := fun pd => outside
      (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp pm).2,pd,ap.ne'⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd nd]
  have logs : log (a:ℝ)=
      ∑ p ∈ primesTo M, (a.factorization p:ℝ)*log p := by
    have cast : (∏ p ∈ primesTo M, (p:ℝ)^a.factorization p)=(a:ℝ) := by
      exact_mod_cast product
    rw [← cast,log_prod _ _ (fun p hp => pow_ne_zero _
      (by exact_mod_cast (mem_filter.mp hp).2.ne_zero))]
    simp only [log_pow]
  refine ⟨sum_nonneg (fun p hp => le_min
    (mul_nonneg (price p hp).1 (Nat.cast_nonneg _)) (by norm_num)),?_,?_⟩
  · exact sum_le_sum fun p hp => (min_le_left _ _).trans
      (mul_le_of_le_one_left (Nat.cast_nonneg _) (price p hp).2)
  · apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
    calc
      _ ≤ ∑ p ∈ primesTo M, (a.factorization p:ℝ)*log p := by
        rw [cappedAdaptiveOmega,sum_mul]
        exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
          (log_le_log (by norm_num) (by exact_mod_cast (mem_filter.mp hp).2.two_le))
          (Nat.cast_nonneg _)
      _ = log (a:ℝ) := logs.symm
      _ ≤ log (M:ℝ) := log_le_log (Nat.cast_pos.mpr ap) (Nat.cast_le.mpr am)

private theorem adaptive_layer_series (p J : ℕ) (x : ℝ)
    (pp : p.Prime) (x1 : 1 ≤ x) (xp : x < (p:ℝ)) :
    (∑ j ∈ range (J+1), exponentialLayer x j/(p:ℝ)^j) ≤
      1+(x-1)/((p:ℝ)-x) := by
  let r := x/(p:ℝ)
  have pr : (0:ℝ)<p := Nat.cast_pos.mpr pp.pos
  have rn : 0 ≤ r := div_nonneg (by linarith) pr.le
  have rl : r<1 := (div_lt_one pr).mpr xp
  have localEq : (∑ j ∈ range (J+1), exponentialLayer x j/(p:ℝ)^j) =
      1+((x-1)/(p:ℝ))*∑ j ∈ range J, r^j := by
    rw [sum_range_succ',mul_sum]
    simp only [exponentialLayer,pow_zero,div_one]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro j hj
    simp only [exponentialLayer,pow_succ,div_pow,r]
    ring
  have geo : (∑ j ∈ range J, r^j) ≤ 1/(1-r) := by
    simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := J) rn rl
  rw [localEq]
  refine (add_le_add_left (mul_le_mul_of_nonneg_left geo
    (div_nonneg (sub_nonneg.mpr x1) pr.le)) 1).trans_eq ?_
  have rne : 1-r ≠ 0 := (sub_pos.mpr rl).ne'
  dsimp only [r] at rne ⊢
  field_simp [pr.ne',rne,(sub_pos.mpr xp).ne']
  <;> ring

/-- The report's positive (3/2)^Omega expansion, with its L^(1/2)
factor retained. Only the absolute constant is made explicit. -/
private theorem adaptive_omega_moment (M : ℕ) (hm : 2 ≤ M) :
    (∑ a ∈ window 0 M, exp (log (3/2)*cappedAdaptiveOmega M a))/(M:ℝ) ≤
      exp (cappedAdaptiveMomentConstant+log (log (M:ℝ))/2) := by
  classical
  let P := primesTo M
  let c := fun (_ j : ℕ) => exponentialLayer (3/2) j
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2
  have cn : ∀ p ∈ P, ∀ j ∈ range (M+1), 0 ≤ c p j := by
    intro p hp j hj
    cases j with
    | zero => norm_num [c,exponentialLayer]
    | succ j =>
      exact sub_nonneg.mpr (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤3/2) (Nat.le_succ j))
  have identity (a : ℕ) (ha : a ∈ window 0 M) :
      exp (log (3/2)*cappedAdaptiveOmega M a) =
        ∏ p ∈ P, ∑ j ∈ range (M+1), if p^j ∣ a then c p j else 0 := by
    rw [cappedAdaptiveOmega,mul_sum,exp_sum]
    apply prod_congr rfl
    intro p hp
    rw [exponential_layers a p M (mem_Ioc.mp ha).1.ne' (pp p hp)
      ((Nat.factorization_lt p (mem_Ioc.mp ha).1.ne').le.trans (by simpa only [zero_add] using (mem_Ioc.mp ha).2))]
    calc
      _ = exp ((a.factorization p:ℝ)*log (3/2)) := by congr 1; ring
      _ = (3/2:ℝ)^a.factorization p := by
        rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ)<3/2)]
  rw [sum_congr rfl identity]
  refine (canonical_divisor_layer_product M P (fun _ => M) c
    (by omega) pp cn).trans ?_
  let r := fun p : ℕ => (1/2:ℝ)/p+3*(log p/((p:ℝ)*(p-1)))/log 2
  have point (p : ℕ) (hp : p ∈ P) :
      (∑ j ∈ range (M+1), c p j/(p:ℝ)^j) ≤ exp (r p) := by
    have p2 : (2:ℝ) ≤ p := by exact_mod_cast (pp p hp).two_le
    have pr : (0:ℝ)<p := by linarith
    have gap : 0 < (p:ℝ)-3/2 := by linarith
    have pm : 0 < (p:ℝ)-1 := by linarith
    have localBound := adaptive_layer_series p M (3/2) (pp p hp) (by norm_num) (by linarith)
    have rational : ((3/2:ℝ)-1)/((p:ℝ)-3/2) ≤
        (1/2:ℝ)/p+3/((p:ℝ)*(p-1)) := by
      apply (div_le_iff₀ gap).mpr
      have eq : ((1/2:ℝ)/p+3/((p:ℝ)*(p-1)))*((p:ℝ)-3/2) =
          (((p:ℝ)-1)/2+3)*((p:ℝ)-3/2)/((p:ℝ)*(p-1)) := by
        field_simp [pr.ne',pm.ne'] <;> ring
      rw [eq]
      apply (le_div_iff₀ (mul_pos pr pm)).mpr
      nlinarith only [p2]
    have logbound : 3/((p:ℝ)*(p-1)) ≤
        3*(log p/((p:ℝ)*(p-1)))/log 2 := by
      apply (le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
      have h := log_le_log (by norm_num : (0:ℝ)<2) p2
      have scaled := mul_le_mul_of_nonneg_left h
        (show 0 ≤ 3/((p:ℝ)*(p-1)) by positivity)
      convert scaled using 1 <;> ring
    exact localBound.trans ((add_le_add_left (rational.trans
      (add_le_add_left logbound _)) 1).trans
        (by simpa only [add_comm] using add_one_le_exp (r p)))
  calc
    _ ≤ ∏ p ∈ P, exp (r p) := Finset.prod_le_prod
      (fun p hp => sum_nonneg fun j hj => div_nonneg (cn p hp j hj) (by positivity)) point
    _ = exp (∑ p ∈ P, r p) := (exp_sum _ _).symm
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have recip := prime_reciprocal_loglog_upper M hm
      have tail := prime_log_tail M
      dsimp only [r,cappedAdaptiveMomentConstant]
      have sumEq : (∑ p ∈ P, ((1/2:ℝ)/p+3*(log p/((p:ℝ)*(p-1)))/log 2)) =
          (1/2:ℝ)*(∑ p ∈ primesTo M, 1/(p:ℝ))+
            (3/log 2)*(∑ p ∈ primesTo M, log p/((p:ℝ)*(p-1))) := by
        dsimp only [P]
        simp only [sum_add_distrib,mul_sum]
        congr 1 <;> apply sum_congr rfl <;> intros <;> ring
      rw [sumEq]
      have first := mul_le_mul_of_nonneg_left recip (by norm_num : (0:ℝ)≤1/2)
      have second := mul_le_mul_of_nonneg_left tail
        (show 0≤3/log (2:ℝ) by positivity)
      exact (add_le_add first second).trans_eq (by ring)

private theorem adaptive_smooth_log (U a : ℕ) :
    log (cappedAdaptiveSmoothPart U a:ℝ)=
      ∑ p ∈ primesTo U, (a.factorization p:ℝ)*log p := by
  rw [cappedAdaptiveSmoothPart,Nat.cast_prod]
  simp only [Nat.cast_pow]
  rw [log_prod _ _ (fun p hp => pow_ne_zero _
    (by exact_mod_cast (mem_filter.mp hp).2.ne_zero))]
  simp only [log_pow]

private theorem adaptive_smooth_moment_two_fifths (M U : ℕ) (mp : 0<M) :
    (∑ a ∈ window 0 M, exp ((2/5:ℝ)*log (cappedAdaptiveSmoothPart U a:ℝ)))/(M:ℝ) ≤
      ∏ p ∈ primesTo U, (1-(p:ℝ)^(-(3/5:ℝ)))⁻¹ := by
  classical
  let P := primesTo U
  let x := fun p : ℕ => exp ((2/5:ℝ)*log p)
  let c := fun p j => exponentialLayer (x p) j
  have pp (p : ℕ) (hp : p ∈ P) : p.Prime := (mem_filter.mp hp).2
  have xp (p : ℕ) (hp : p ∈ P) : 1 ≤ x p ∧ x p < (p:ℝ) := by
    have lp : 0 < log (p:ℝ) := log_pos (by exact_mod_cast (pp p hp).one_lt)
    constructor
    · exact one_le_exp (mul_nonneg (by norm_num) lp.le)
    · exact (exp_lt_exp.mpr (by nlinarith : (2/5:ℝ)*log p < log p)).trans_eq
        (exp_log (Nat.cast_pos.mpr (pp p hp).pos))
  have cn : ∀ p ∈ P, ∀ j ∈ range (M+1), 0 ≤ c p j := by
    intro p hp j hj
    cases j with
    | zero => norm_num [c,exponentialLayer]
    | succ j => exact sub_nonneg.mpr (pow_le_pow_right₀ (xp p hp).1 (Nat.le_succ j))
  have identity (a : ℕ) (ha : a ∈ window 0 M) :
      exp ((2/5:ℝ)*log (cappedAdaptiveSmoothPart U a:ℝ)) =
        ∏ p ∈ P, ∑ j ∈ range (M+1), if p^j ∣ a then c p j else 0 := by
    rw [adaptive_smooth_log,mul_sum,exp_sum]
    apply prod_congr rfl
    intro p hp
    rw [exponential_layers a p M (mem_Ioc.mp ha).1.ne' (pp p hp)
      ((Nat.factorization_lt p (mem_Ioc.mp ha).1.ne').le.trans (by simpa only [zero_add] using (mem_Ioc.mp ha).2))]
    dsimp [x]
    rw [← exp_nat_mul]
    congr 1
    ring
  rw [sum_congr rfl identity]
  refine (canonical_divisor_layer_product M P (fun _ => M) c mp pp cn).trans ?_
  apply Finset.prod_le_prod
  · intro p hp
    exact sum_nonneg fun j hj => div_nonneg (cn p hp j hj) (by positivity)
  · intro p hp
    have pr : (0:ℝ)<p := Nat.cast_pos.mpr (pp p hp).pos
    have gap : 0 < (p:ℝ)-x p := sub_pos.mpr (xp p hp).2
    have power : (p:ℝ)^(-(3/5:ℝ))=x p/(p:ℝ) := by
      calc
        _ = exp ((2/5:ℝ)*log p-log p) := by
          rw [rpow_def_of_pos pr]
          congr 1
          ring
        _ = exp ((2/5:ℝ)*log p)/exp (log p) := exp_sub _ _
        _ = _ := by rw [exp_log pr]
    rw [power]
    refine (adaptive_layer_series p M (x p) (pp p hp) (xp p hp).1 (xp p hp).2).trans ?_
    apply (le_of_eq (show 1+(x p-1)/((p:ℝ)-x p) =
      ((p:ℝ)-1)/((p:ℝ)-x p) by field_simp [gap.ne'])).trans
    have frac : ((p:ℝ)-1)/((p:ℝ)-x p) ≤ (p:ℝ)/((p:ℝ)-x p) :=
      div_le_div_of_nonneg_right (by linarith) gap.le
    have difference : 1-x p/(p:ℝ) ≠ 0 :=
      (sub_pos.mpr ((div_lt_one pr).mpr (xp p hp).2)).ne'
    exact frac.trans_eq (by field_simp [pr.ne',gap.ne',difference])

private theorem adaptive_smooth_price_from_moment (M U : ℕ) (A : Finset ℕ)
    (z : ℕ → ℝ) (θ K : ℝ) (mp : 0<M) (tp : 0<θ)
    (src : A ⊆ window 0 M)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (moment : (∑ a ∈ window 0 M,
      exp (θ*log (cappedAdaptiveSmoothPart U a:ℝ)))/(M:ℝ) ≤ K) :
    (∑ a ∈ A.filter (fun a => exp ((4/5:ℝ)*log (M:ℝ)) <
      (cappedAdaptiveSmoothPart U a:ℝ)), cappedActualLoad M z a) ≤
      (log (M:ℝ)/log 2)*(M:ℝ)*K*exp (-θ*((4/5:ℝ)*log (M:ℝ))) := by
  classical
  let D := A.filter (fun a => exp ((4/5:ℝ)*log (M:ℝ)) <
    (cappedAdaptiveSmoothPart U a:ℝ))
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr mp
  have mark : (D.card:ℝ)*exp (θ*((4/5:ℝ)*log (M:ℝ))) ≤ (M:ℝ)*K := by
    calc
      _ = ∑ _a ∈ D, exp (θ*((4/5:ℝ)*log (M:ℝ))) := by simp
      _ ≤ ∑ a ∈ D, exp (θ*log (cappedAdaptiveSmoothPart U a:ℝ)) := by
        apply sum_le_sum
        intro a ha
        have large := (mem_filter.mp ha).2
        have lg := log_le_log (exp_pos _) large.le
        rw [log_exp] at lg
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left lg tp.le)
      _ ≤ ∑ a ∈ window 0 M, exp (θ*log (cappedAdaptiveSmoothPart U a:ℝ)) :=
        sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans src)
          (fun _ _ _ => (exp_pos _).le)
      _ ≤ _ := by simpa [mul_comm] using (div_le_iff₀ mr).mp moment
  have count : (D.card:ℝ) ≤ (M:ℝ)*K*exp (-θ*((4/5:ℝ)*log (M:ℝ))) := by
    rw [neg_mul,exp_neg,← div_eq_mul_inv]
    exact (le_div_iff₀ (exp_pos _)).mpr mark
  have lp : 0 ≤ log (M:ℝ)/log 2 :=
    div_nonneg (log_nonneg (by exact_mod_cast (show 1≤M from mp)))
      (log_pos (by norm_num)).le
  calc
    _ ≤ ∑ _a ∈ D, log (M:ℝ)/log 2 := sum_le_sum fun a ha =>
      ((adaptive_source_price M a z (src (mem_filter.mp ha).1) price).2.1).trans
        (adaptive_source_price M a z (src (mem_filter.mp ha).1) price).2.2
    _ = (log (M:ℝ)/log 2)*(D.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left count lp

private theorem adaptive_smooth_moment_one_over_V (M U : ℕ) (V : ℝ)
    (mp : 0<M) (up : 0<U) (vl : 20 ≤ log (U:ℝ)) (uv : log (U:ℝ) ≤ V) :
    (∑ a ∈ window 0 M,
      exp (log (cappedAdaptiveSmoothPart U a:ℝ)/V))/(M:ℝ) ≤ exp (8*exp 1) := by
  have vp : 0<V := by linarith
  have ul : 0<log (U:ℝ) := by linarith
  have identity (a : ℕ) :
      exp (log (cappedAdaptiveSmoothPart U a:ℝ)/log (U:ℝ)) =
        ∏ p ∈ primesTo U, exp (log p/log (U:ℝ))^a.factorization p := by
    rw [adaptive_smooth_log,div_eq_mul_inv,sum_mul,exp_sum]
    apply prod_congr rfl
    intro p hp
    rw [← exp_nat_mul]
    congr 1
    ring
  refine (div_le_div_of_nonneg_right (sum_le_sum (fun a ha => ?_))
    (Nat.cast_nonneg M)).trans (slow_smooth_moment U M mp up vl)
  rw [← identity]
  apply exp_le_exp.mpr
  have hp : 0 < cappedAdaptiveSmoothPart U a :=
    prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
  have hn : 0 ≤ log (cappedAdaptiveSmoothPart U a:ℝ) :=
    log_nonneg (by exact_mod_cast hp)
  exact (div_le_div_iff₀ vp ul).mpr (mul_le_mul_of_nonneg_left uv hn)

private theorem adaptive_cutoff_log (M : ℕ) (A : Finset ℕ)
    (large : 20 ≤ log (log (M:ℝ))) :
    0 < cappedAdaptiveU M A ∧ 20 ≤ log (cappedAdaptiveU M A:ℝ) ∧
      log (cappedAdaptiveU M A:ℝ) ≤ cappedAdaptiveV M A := by
  let V := cappedAdaptiveV M A
  let U := cappedAdaptiveU M A
  have v40 : 40 ≤ V := by
    have h := le_max_left (2*log (log (M:ℝ)))
      (log (M:ℝ)/((cappedAdaptiveB M A)^2*log (cappedAdaptiveB M A)))
    change _ ≤ V at h
    linarith only [large,h]
  have u1 : 1 ≤ U := Nat.le_floor (by simpa using one_le_exp (by linarith : 0≤V))
  have ur : (0:ℝ)<U := Nat.cast_pos.mpr u1
  have upper : (U:ℝ) ≤ exp V := Nat.floor_le (exp_pos V).le
  have twice : exp V ≤ 2*(U:ℝ) := by
    have one : (1:ℝ)≤U := by exact_mod_cast u1
    have round := Nat.lt_floor_add_one (exp V)
    change exp V < (U:ℝ)+1 at round
    linarith only [one,round]
  have loglow := log_le_log (exp_pos V) twice
  rw [log_exp,log_mul (by norm_num : (2:ℝ)≠0) ur.ne'] at loglow
  have l2 : log (2:ℝ) ≤ 1 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact ⟨u1,by linarith only [v40,loglow,l2],
    by simpa only [log_exp] using log_le_log ur upper⟩

/-- §3, the two Rankin branches applied to the actual source exception.
The second Euler product is evaluated with theta=2/5, so its negative
exponent is exactly -8L/25 before the checked subpower allowance. -/
theorem capped_actual_adaptive_rankin_branches :
    ∀ᶠ M : ℕ in atTop, ∀ (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      let L := log (M:ℝ)
      let D := log L
      let B := cappedAdaptiveB M A
      let V := cappedAdaptiveV M A
      let U := cappedAdaptiveU M A
      let Q := A.filter (fun a => exp ((4/5:ℝ)*L) <
        (cappedAdaptiveSmoothPart U a:ℝ))
      (2*D ≤ L/(B^2*log B) →
        (∑ a ∈ Q, cappedActualLoad M z a) ≤
          (L/log 2)*(M:ℝ)*exp (8*exp 1-(4/5:ℝ)*B^2*log B)) ∧
      (L/(B^2*log B) ≤ 2*D →
        (∑ a ∈ Q, cappedActualLoad M z a) ≤
          (L/log 2)*(M:ℝ)*exp (-(8/25:ℝ)*L)*((M:ℝ)^(1/100:ℝ))) := by
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  have growth := profile_euler_subpower 2 (3/5) (1/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℕ),dt.eventually_ge_atTop 20,growth]
    with M hm hd euler
  intro A z src price L D B U Q
  let V := cappedAdaptiveV M A
  change 20 ≤ log (log (M:ℝ)) at hd
  have mp : 0<M := by omega
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr mp
  have lp : 0<L := log_pos (by exact_mod_cast (show 1<M by omega))
  have db : D ≤ B := le_max_right _ _
  have bp : 0<B := (show 0<D by change 0 < log (log (M:ℝ)); linarith only [hd]).trans_le db
  have b20 : 20 ≤ B := hd.trans db
  have ell : 0<log B := log_pos (by linarith only [b20])
  have den : 0<B^2*log B := mul_pos (sq_pos_of_pos bp) ell
  have scales := adaptive_cutoff_log M A hd
  have vp : 0<V := by
    have h := le_max_left (2*D) (L/(B^2*log B))
    change _≤V at h
    linarith only [hd,h]
  constructor
  · intro branch
    have veq : V=L/(B^2*log B) := max_eq_right branch
    have moment := adaptive_smooth_moment_one_over_V M U V mp scales.1 scales.2.1 scales.2.2
    have upper := adaptive_smooth_price_from_moment M U A z (1/V) (exp (8*exp 1))
      mp (by positivity) src price (by simpa only [one_div_mul_eq_div] using moment)
    have exponent : -(1/V)*((4/5:ℝ)*L)=-((4/5:ℝ)*B^2*log B) := by
      rw [veq]
      field_simp [lp.ne',den.ne']
      <;> ring
    rw [exponent] at upper
    simpa only [Q,L,exp_sub,exp_neg,div_eq_mul_inv,mul_assoc] using upper
  · intro branch
    have veq : V=2*D := max_eq_left branch
    have uL : (U:ℝ) ≤ L^2 := by
      have floor : (U:ℝ) ≤ exp V := Nat.floor_le (exp_pos V).le
      have eq : exp V=L^2 := by
        calc
          _ = exp ((2:ℕ)*log L) := by rw [veq]; rfl
          _ = L^2 := by rw [exp_nat_mul,exp_log lp]
      exact floor.trans_eq eq
    have size : ((primesTo U).card:ℝ) ≤ L^(2:ℝ) := by
      have sub : primesTo U ⊆ window 0 U := by
        intro p hp
        have hle : p ≤ U := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
        exact mem_Ioc.mpr ⟨(mem_filter.mp hp).2.pos,by simpa only [zero_add] using hle⟩
      have count : ((primesTo U).card:ℝ) ≤ U := by
        exact_mod_cast (card_le_card sub).trans_eq (by simp [window])
      simpa only [rpow_two] using count.trans uL
    have product := euler (primesTo U) (fun p hp => (mem_filter.mp hp).2) size
    have moment := (adaptive_smooth_moment_two_fifths M U mp).trans product
    have upper := adaptive_smooth_price_from_moment M U A z (2/5) ((M:ℝ)^(1/100:ℝ))
      mp (by norm_num) src price moment
    have exponent : -(2/5:ℝ)*((4/5:ℝ)*L)=-(8/25:ℝ)*L := by ring
    rw [exponent] at upper
    convert upper using 1 <;> ring

theorem capped_actual_adaptive_high_omega_price (M : ℕ) (A : Finset ℕ)
    (z : ℕ → ℝ) (hm : 2 ≤ M) (src : A ⊆ window 0 M)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) :
    let B := cappedAdaptiveB M A
    let Q := A.filter (fun a => cappedAdaptiveRankConstant*B < cappedAdaptiveOmega M a)
    (∑ a ∈ Q, cappedActualLoad M z a) ≤
      (log (M:ℝ)/log 2)*(M:ℝ)*
        exp (cappedAdaptiveMomentConstant+log (log (M:ℝ))/2-8*B) := by
  classical
  intro B Q
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have θp : 0 < log (3/2:ℝ) := log_pos (by norm_num)
  have moment := (div_le_iff₀ mr).mp (adaptive_omega_moment M hm)
  have mark : (Q.card:ℝ)*exp (8*B) ≤
      (M:ℝ)*exp (cappedAdaptiveMomentConstant+log (log (M:ℝ))/2) := by
    calc
      _ = ∑ _a ∈ Q, exp (8*B) := by simp
      _ ≤ ∑ a ∈ Q, exp (log (3/2)*cappedAdaptiveOmega M a) := by
        apply sum_le_sum
        intro a ha
        have h := mul_le_mul_of_nonneg_left (mem_filter.mp ha).2.le θp.le
        have eq : log (3/2)*cappedAdaptiveRankConstant*B=8*B := by
          dsimp only [cappedAdaptiveRankConstant]
          field_simp [θp.ne'] <;> ring
        rw [← mul_assoc,eq] at h
        exact exp_le_exp.mpr h
      _ ≤ ∑ a ∈ window 0 M, exp (log (3/2)*cappedAdaptiveOmega M a) :=
        sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans src)
          (fun _ _ _ => (exp_pos _).le)
      _ ≤ _ := by simpa only [mul_comm] using moment
  have count : (Q.card:ℝ) ≤
      (M:ℝ)*exp (cappedAdaptiveMomentConstant+log (log (M:ℝ))/2-8*B) := by
    rw [exp_sub,← mul_div_assoc]
    exact (le_div_iff₀ (exp_pos _)).mpr mark
  have ln : 0 ≤ log (M:ℝ)/log 2 :=
    div_nonneg (log_nonneg (by exact_mod_cast (show 1≤M by omega)))
      (log_pos (by norm_num)).le
  calc
    _ ≤ ∑ _a ∈ Q, log (M:ℝ)/log 2 := sum_le_sum fun a ha =>
      ((adaptive_source_price M a z (src (mem_filter.mp ha).1) price).2.1).trans
        (adaptive_source_price M a z (src (mem_filter.mp ha).1) price).2.2
    _ = (log (M:ℝ)/log 2)*(Q.card:ℝ) := by simp [mul_comm]
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left count ln

private theorem adaptive_source_normalization (L m n t D x : ℝ)
    (size : m=n*exp t) (scale : exp D=L) :
    (L/log 2)*m*exp x=(n/log 2)*exp (t+D+x) := by
  rw [size,← scale,exp_add,exp_add]
  ring

set_option maxHeartbeats 800000 in
/-- §3 (5) and both actual source deletions, uniformly through
t <= 3 log M/10 with the original adaptive cutoff. The lower speed
condition is needed later in the report, not for these source exceptions.
The exceptional sum is full capped price, not an excess or a row count.
No estimate of the requested upper-strip objective is a premise. -/
theorem capped_actual_adaptive_source_exceptions (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      let B := cappedAdaptiveB M A
      let U := cappedAdaptiveU M A
      let R := A.filter (fun a => cappedAdaptiveOmega M a ≤ cappedAdaptiveRankConstant*B ∧
        (cappedAdaptiveSmoothPart U a:ℝ) ≤ exp ((4/5:ℝ)*log (M:ℝ)))
      (∑ a ∈ A\R, cappedActualLoad M z a) ≤ ε*(A.card:ℝ) ∧
      (∀ a ∈ R, cappedActualLoad M z a ≤ cappedAdaptiveRankConstant*B ∧
        (M:ℝ)^(1/5:ℝ) ≤ (M:ℝ)/(cappedAdaptiveSmoothPart U a:ℝ)) ∧
      (∑ a ∈ A, cappedActualLoad M z a) ≤
        cappedAdaptiveRankConstant*(A.card:ℝ)*B ∧
      (0 ≤ objective A (window s M) (cappedActualLoad M z) →
        (∑ b ∈ window s M, max (cappedActualLoad M z b-1) 0) ≤
          cappedAdaptiveRankConstant*(A.card:ℝ)*B) := by
  classical
  let C := cappedAdaptiveMomentConstant
  let K := (exp C+exp (8*exp 1)+1)/log 2
  have l2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have θp : 0<log (3/2:ℝ) := log_pos (by norm_num)
  have kp : 0<K := by dsimp [K]; positivity
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  have smallLog := lt.eventually
    (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ)<1/200))
  filter_upwards [eventually_ge_atTop (2:ℕ),dt.eventually_ge_atTop (max 20 C),
    lt.eventually_ge_atTop (K/ε),smallLog,capped_actual_adaptive_rankin_branches]
    with M hm hd hk logsmall rankin
  intro s A z src ne price range B U R
  let L := log (M:ℝ)
  let D := log L
  let t := cappedAdaptiveT M A
  let n := (A.card:ℝ)
  let Q := A.filter (fun a => cappedAdaptiveRankConstant*B < cappedAdaptiveOmega M a)
  let H := A.filter (fun a => exp ((4/5:ℝ)*L) < (cappedAdaptiveSmoothPart U a:ℝ))
  have mp : 0<M := by omega
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr mp
  have np : 0<n := Nat.cast_pos.mpr (card_pos.mpr ne)
  have lp : 0<L := log_pos (by exact_mod_cast (show 1<M by omega))
  have d20 : 20≤D := (le_max_left _ _).trans hd
  have dn : 0≤D := by linarith only [d20]
  have db : D≤B := le_max_right _ _
  have tb : t≤B := le_max_left _ _
  have bp : 0<B := (show 0<D by linarith only [d20]).trans_le db
  have cb : C≤B := ((le_max_right _ _).trans hd).trans db
  have ell1 : 1≤log B := (le_log_iff_exp_le bp).mpr (by
    have e : exp (1:ℝ)≤20 := by linarith only [exp_one_lt_d9]
    exact e.trans (d20.trans db))
  have sourceSize : (M:ℝ)=n*exp t := by
    have expT : exp t=(M:ℝ)/n := exp_log (div_pos mr np)
    rw [expT]
    field_simp [np.ne'] <;> ring
  have expD : exp D=L := exp_log lp
  have loggap : 2*D≤L/100 := by
    change ‖log L‖ ≤ (1/200:ℝ)*‖L‖ at logsmall
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg dn,abs_of_pos lp] at logsmall
    linarith only [logsmall]
  have high := capped_actual_adaptive_high_omega_price M A z hm src price
  change (∑ a ∈ Q, cappedActualLoad M z a) ≤
    (L/log 2)*(M:ℝ)*exp (C+D/2-8*B) at high
  have highPaid : (∑ a ∈ Q, cappedActualLoad M z a) ≤
      (exp C/log 2)*n*exp (-D) := by
    refine high.trans ?_
    calc
      _ = (n/log 2)*exp (C+t+D+D/2-8*B) := by
        have eq := adaptive_source_normalization L (M:ℝ) n t D (C+D/2-8*B) sourceSize expD
        rwa [show t+D+(C+D/2-8*B)=C+t+D+D/2-8*B by ring] at eq
      _ ≤ (n/log 2)*exp (C-D) := mul_le_mul_of_nonneg_left
        (exp_le_exp.mpr (by linarith only [tb,db,bp.le])) (by positivity)
      _ = _ := by rw [exp_sub,exp_neg]; ring
  have smooth := rankin A z src price
  have smoothPaid : (∑ a ∈ H, cappedActualLoad M z a) ≤
      ((exp (8*exp 1)+1)/log 2)*n*exp (-D) := by
    rcases le_total (2*D) (L/(B^2*log B)) with branch|branch
    · have full := smooth.1 branch
      have square := mul_nonneg bp.le (sub_nonneg.mpr (d20.trans db))
      have weighted := mul_le_mul_of_nonneg_left ell1 (sq_nonneg B)
      have saving : 4*B ≤ (4/5:ℝ)*B^2*log B := by
        nlinarith only [square,weighted,bp.le]
      have paid : (∑ a ∈ H, cappedActualLoad M z a) ≤
          (exp (8*exp 1)/log 2)*n*exp (-D) := by
        refine full.trans ?_
        calc
          _ = (n/log 2)*exp (8*exp 1+t+D-(4/5:ℝ)*B^2*log B) := by
            have eq := adaptive_source_normalization L (M:ℝ) n t D
              (8*exp 1-(4/5:ℝ)*B^2*log B) sourceSize expD
            rwa [show t+D+(8*exp 1-(4/5:ℝ)*B^2*log B)=
              8*exp 1+t+D-(4/5:ℝ)*B^2*log B by ring] at eq
          _ ≤ (n/log 2)*exp (8*exp 1-D) := mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (by linarith only [saving,tb,db,bp.le])) (by positivity)
          _ = _ := by rw [exp_sub,exp_neg]; ring
      exact paid.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) l2.le) np.le)
        (exp_pos _).le)
    · have full := smooth.2 branch
      have paid : (∑ a ∈ H, cappedActualLoad M z a) ≤ (1/log 2)*n*exp (-D) := by
        refine full.trans ?_
        calc
          _ = (n/log 2)*exp (t+D-(31/100:ℝ)*L) := by
            have power : (M:ℝ)^(1/100:ℝ)=exp ((1/100:ℝ)*L) := by
              rw [rpow_def_of_pos mr]
              congr 1
              ring
            have ex : exp (-(8/25:ℝ)*L)*exp ((1/100:ℝ)*L) =
                exp (-(31/100:ℝ)*L) := by rw [← exp_add]; congr 1 <;> ring
            rw [power,mul_assoc ((L/log 2)*(M:ℝ)),ex]
            simpa only [sub_eq_add_neg, neg_mul] using adaptive_source_normalization
              L (M:ℝ) n t D (-(31/100:ℝ)*L) sourceSize expD
          _ ≤ (n/log 2)*exp (-D) := mul_le_mul_of_nonneg_left
            (exp_le_exp.mpr (by change t≤(3/10:ℝ)*L at range; linarith only [range,loggap]))
            (by positivity)
          _ = _ := by ring
      exact paid.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_add_of_nonneg_left (exp_pos _).le) l2.le) np.le)
        (exp_pos _).le)
  have deleted : A\R ⊆ Q∪H := by
    intro a ha
    obtain ⟨aa,ar⟩ := mem_sdiff.mp ha
    by_cases rank : cappedAdaptiveOmega M a ≤ cappedAdaptiveRankConstant*B
    · exact mem_union_right _ (mem_filter.mpr ⟨aa,lt_of_not_ge (fun small =>
        ar (mem_filter.mpr ⟨aa,rank,small⟩))⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨aa,lt_of_not_ge rank⟩)
  have positive (a : ℕ) (ha : a∈A) : 0≤cappedActualLoad M z a :=
    (adaptive_source_price M a z (src ha) price).1
  have unionBound : (∑ a ∈ Q∪H, cappedActualLoad M z a) ≤
      (∑ a ∈ Q, cappedActualLoad M z a)+(∑ a ∈ H, cappedActualLoad M z a) := by
    have eq := sum_union_inter (s₁:=Q) (s₂:=H) (f:=cappedActualLoad M z)
    have pn : 0≤∑ a ∈ Q∩H, cappedActualLoad M z a := sum_nonneg fun a ha =>
      positive a (mem_filter.mp (mem_inter.mp ha).1).1
    linarith only [eq,pn]
  have exception : (∑ a ∈ A\R, cappedActualLoad M z a) ≤ ε*n := by
    have unionPositive (a : ℕ) (ha : a∈Q∪H) : 0≤cappedActualLoad M z a := by
      rcases mem_union.mp ha with hq|hh
      · exact positive a (mem_filter.mp hq).1
      · exact positive a (mem_filter.mp hh).1
    have paid := (sum_le_sum_of_subset_of_nonneg deleted
      (fun a ha _ => unionPositive a ha)).trans
        (unionBound.trans (add_le_add highPaid smoothPaid))
    have small : K*exp (-D) ≤ ε := by
      rw [exp_neg,expD,← div_eq_mul_inv]
      exact (div_le_iff₀ lp).mpr (by
        have h := (div_le_iff₀ ep).mp hk
        linarith only [h])
    have eq : (exp C/log 2)*n*exp (-D)+
        ((exp (8*exp 1)+1)/log 2)*n*exp (-D)=(K*exp (-D))*n := by
      dsimp only [K]
      ring
    exact paid.trans (eq.le.trans (mul_le_mul_of_nonneg_right small np.le))
  have mean : (∑ a ∈ A, cappedActualLoad M z a) ≤ cappedAdaptiveRankConstant*n*B := by
    have moment := (div_le_iff₀ mr).mp (adaptive_omega_moment M hm)
    have jensen := deleted_load_le_log_moment A (window 0 M) src ne
      (cappedAdaptiveOmega M) (log (3/2)) (exp (C+D/2)) θp
      (by simpa [window,mul_comm] using moment)
    simp only [window,Nat.card_Ioc,Nat.zero_add,Nat.sub_zero] at jensen
    have logarithm : log (exp (C+D/2)*(M:ℝ)/n)=C+D/2+t := by
      rw [log_div (by positivity) np.ne',log_mul (exp_pos _).ne' mr.ne',log_exp]
      change _ = _+log ((M:ℝ)/n)
      rw [log_div mr.ne' np.ne']
      ring
    have priced : (∑ a ∈ A, cappedActualLoad M z a) ≤ ∑ a ∈ A, cappedAdaptiveOmega M a :=
      sum_le_sum fun a ha => (adaptive_source_price M a z (src ha) price).2.1
    refine priced.trans (jensen.trans ?_)
    rw [logarithm]
    dsimp only [cappedAdaptiveRankConstant]
    have estimate : C+D/2+t≤8*B := by linarith only [cb,db,tb,bp.le]
    convert mul_le_mul_of_nonneg_left estimate (show 0≤n/log (3/2) by positivity) using 1 <;> ring
  refine ⟨exception,?_,mean,?_⟩
  · intro a ha
    obtain ⟨aa,rank,small⟩ := mem_filter.mp ha
    refine ⟨((adaptive_source_price M a z (src aa) price).2.1).trans rank,?_⟩
    have hp : 0<cappedAdaptiveSmoothPart U a :=
      prod_pos fun p hp => pow_pos (mem_filter.mp hp).2.pos _
    have hr : (0:ℝ)<cappedAdaptiveSmoothPart U a := Nat.cast_pos.mpr hp
    apply (le_div_iff₀ hr).mpr
    refine (mul_le_mul_of_nonneg_left small (rpow_nonneg mr.le _)).trans_eq ?_
    rw [rpow_def_of_pos mr,← exp_add,show log (M:ℝ)*(1/5:ℝ)+(4/5:ℝ)*log (M:ℝ)=
      log (M:ℝ) by ring,exp_log mr]
  · intro good
    unfold objective at good
    linarith only [good,mean]

private theorem adaptive_basic_scales (M : ℕ) (A : Finset ℕ)
    (hm : 2≤M) (hd : 20≤log (log (M:ℝ)))
    (range : cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ)) :
    let L := log (M:ℝ)
    let D := log L
    let B := cappedAdaptiveB M A
    let ell := cappedAdaptiveEll M A
    let V := cappedAdaptiveV M A
    0<L ∧ 20≤B ∧ 1≤ell ∧ B≤L ∧ ell≤D ∧ 0<V ∧
      V≤2*D+L/(B^2*ell) := by
  intro L D B ell V
  have lp : 0<L := log_pos (by exact_mod_cast (show 1<M by omega))
  have db : D≤B := le_max_right _ _
  have b20 : 20≤B := hd.trans db
  have bp : 0<B := by linarith only [b20]
  have lb : B≤L := max_le
    (range.trans (by linarith only [lp.le]))
    (by have h := log_le_sub_one_of_pos lp; change D≤L; linarith only [h])
  have e1 : exp (1:ℝ)≤B := by
    have e20 : exp (1:ℝ)≤20 := by linarith only [exp_one_lt_d9]
    exact e20.trans b20
  have ell1 : 1≤ell := (le_log_iff_exp_le bp).mpr e1
  have vp : 0<V := by
    have h := le_max_left (2*D) (L/(B^2*ell))
    change _≤V at h
    linarith only [hd,h]
  refine ⟨lp,b20,ell1,lb,log_le_log bp lb,vp,?_⟩
  apply max_le
  · exact le_add_of_nonneg_right (by positivity)
  · exact le_add_of_nonneg_left (by linarith only [hd])

/-- The finite inequalities in §3 (4), with U kept real in the scale
inequality and its prime cutoff represented by the equal floored set. -/
theorem capped_actual_adaptive_scales :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      let L := log (M:ℝ)
      let D := log L
      let B := cappedAdaptiveB M A
      let ell := cappedAdaptiveEll M A
      let V := cappedAdaptiveV M A
      L^2 ≤ exp V ∧ D*V/L ≤ 2*D^2/L+1/(B*ell) := by
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (tendsto_log_atTop.comp lt).eventually_ge_atTop 20] with M hm hd
  change 20 ≤ log (log (M:ℝ)) at hd
  intro A range L D B ell V
  obtain ⟨lp,b20,ell1,bl,ed,vp,upper⟩ := adaptive_basic_scales M A hm hd range
  have bp : 0<B := by linarith only [b20]
  have ellp : 0<ell := by linarith only [ell1]
  have dn : 0≤D := by linarith only [hd]
  have db : D≤B := le_max_right _ _
  constructor
  · calc
      L^2 = exp ((2:ℕ)*log L) := by rw [exp_nat_mul,exp_log lp]
      _ ≤ exp V := exp_le_exp.mpr (le_max_left _ _)
  · calc
      D*V/L ≤ D*(2*D+L/(B^2*ell))/L :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left upper dn) lp.le
      _ = 2*D^2/L+(D/B)*(1/(B*ell)) := by
        field_simp [lp.ne',bp.ne',ellp.ne'] <;> ring
      _ ≤ 2*D^2/L+1/(B*ell) := by
        have h := mul_le_mul_of_nonneg_right ((div_le_one bp).mpr db)
          (show 0≤1/(B*ell) by positivity)
        rw [one_mul] at h
        exact add_le_add_left h _

set_option maxHeartbeats 800000 in
/-- The uniform fixed-power little-o estimate in §3 (4), expressed
with an arbitrary positive error and the actual source parameter. -/
theorem capped_actual_adaptive_log_power_budget (a ε : ℝ) (an : 0≤a) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      let L := log (M:ℝ)
      let D := log L
      let ell := cappedAdaptiveEll M A
      ell^a*D*cappedAdaptiveV M A/L ≤ ε := by
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  have first := (isLittleO_log_rpow_rpow_atTop (a+2) (by norm_num : (0:ℝ)<1)).bound
    (show 0<ε/4 by positivity)
  have second := (isLittleO_log_rpow_rpow_atTop a (by norm_num : (0:ℝ)<1)).bound
    (show 0<ε/2 by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp second
  filter_upwards [eventually_ge_atTop (2:ℕ),dt.eventually_ge_atTop (max 20 N),
    lt.eventually first,capped_actual_adaptive_scales] with M hm hd small scale
  intro A range L D ell
  let B := cappedAdaptiveB M A
  let V := cappedAdaptiveV M A
  have d20 : 20≤D := (le_max_left _ _).trans hd
  have dp : 0<D := by linarith only [d20]
  obtain ⟨lp,b20,ell1,bl,ed,vp,upper⟩ := adaptive_basic_scales M A hm d20 range
  have bp : 0<B := by linarith only [b20]
  have ellp : 0<ell := by linarith only [ell1]
  have db : D≤B := le_max_right _ _
  have baseSmall := hN B (((le_max_right _ _).trans hd).trans db)
  have firstBound : D^(a+2) ≤ (ε/4)*L := by
    change ‖D^(a+2)‖ ≤ (ε/4)*‖L^(1:ℝ)‖ at small
    have h : |D^(a+2)| ≤ (ε/4)*|L| := by simpa [Real.norm_eq_abs,rpow_one] using small
    rw [abs_of_pos (show 0<L from lp)] at h
    exact (le_abs_self _).trans h
  have secondBound : ell^a ≤ (ε/2)*B := by
    change ‖ell^a‖ ≤ (ε/2)*‖B^(1:ℝ)‖ at baseSmall
    have h : |ell^a| ≤ (ε/2)*|B| := by simpa [Real.norm_eq_abs,rpow_one] using baseSmall
    rw [abs_of_pos bp] at h
    exact (le_abs_self _).trans h
  have smallFirst : 2*D^(a+2)/L ≤ ε/2 := (div_le_iff₀ lp).mpr
    (by linarith only [firstBound])
  have smallSecond : ell^a/B ≤ ε/2 := (div_le_iff₀ bp).mpr secondBound
  have pricePower : ell^a ≤ D^a := rpow_le_rpow ellp.le ed an
  have reciprocal : 1/(B*ell) ≤ 1/B := one_div_le_one_div_of_le bp
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left ell1 bp.le)
  have powerEq : D^a*D^2=D^(a+2) := by rw [rpow_add dp,rpow_two]
  calc
    ell^a*D*V/L = ell^a*(D*V/L) := by ring
    _ ≤ ell^a*(2*D^2/L+1/(B*ell)) :=
      mul_le_mul_of_nonneg_left (scale A range).2 (rpow_nonneg ellp.le _)
    _ = ell^a*(2*D^2/L)+ell^a*(1/(B*ell)) := mul_add _ _ _
    _ ≤ D^a*(2*D^2/L)+ell^a*(1/B) := add_le_add
      (mul_le_mul_of_nonneg_right pricePower (by positivity))
      (mul_le_mul_of_nonneg_left reciprocal (rpow_nonneg ellp.le _))
    _ = 2*D^(a+2)/L+ell^a/B := by rw [← powerEq]; ring
    _ ≤ ε := by linarith only [smallFirst,smallSecond]

/-- The fixed-power estimate of (4) also covers negative real powers. -/
theorem capped_actual_adaptive_fixed_power_budget (a ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      let L := log (M:ℝ)
      let D := log L
      (cappedAdaptiveEll M A)^a*D*cappedAdaptiveV M A/L ≤ ε := by
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (tendsto_log_atTop.comp lt).eventually_ge_atTop 20,
    capped_actual_adaptive_log_power_budget (max a 0) ε (le_max_right _ _) ep]
    with M hm hd budget
  change 20 ≤ log (log (M:ℝ)) at hd
  intro A range L D
  obtain ⟨lp,b20,ell1,bl,ed,vp,upper⟩ := adaptive_basic_scales M A hm hd range
  have power := rpow_le_rpow_of_exponent_le ell1 (le_max_left a 0)
  have dn : 0≤D := by linarith only [hd]
  have bound := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right power dn) vp.le) lp.le
  exact bound.trans (budget A range)

/-- The V=o(L) consequence of (4), uniform over the original upper range. -/
theorem capped_actual_adaptive_V_budget (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      cappedAdaptiveV M A/log (M:ℝ) ≤ ε := by
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (tendsto_log_atTop.comp lt).eventually_ge_atTop 20,
    capped_actual_adaptive_log_power_budget 0 ε (by norm_num) ep] with M hm hd budget
  change 20 ≤ log (log (M:ℝ)) at hd
  intro A range
  obtain ⟨lp,b20,ell1,bl,ed,vp,upper⟩ := adaptive_basic_scales M A hm hd range
  have h := budget A range
  simp only [rpow_zero,one_mul] at h
  have d1 : 1≤log (log (M:ℝ)) := by linarith only [hd]
  have scaled := mul_le_mul_of_nonneg_right d1 (div_nonneg vp.le lp.le)
  have lower : cappedAdaptiveV M A/log (M:ℝ) ≤
      log (log (M:ℝ))*cappedAdaptiveV M A/log (M:ℝ) := by
    simpa only [one_mul,mul_div_assoc] using scaled
  exact lower.trans h

/-- The last bound of (4), in the equivalent fixed positive exponent
form. Arbitrarily small positive delta is allowed. -/
theorem capped_actual_adaptive_V_subpower (δ : ℝ) (dp : 0<δ) (d1 : δ≤1) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      cappedAdaptiveV M A/log (M:ℝ) ≤ (cappedAdaptiveB M A)^(δ-1) := by
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small := (isLittleO_log_rpow_atTop dp).bound (by norm_num : (0:ℝ)<1/2)
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (tendsto_log_atTop.comp lt).eventually_ge_atTop 20,lt.eventually small]
    with M hm hd bound
  change 20 ≤ log (log (M:ℝ)) at hd
  intro A range
  let L := log (M:ℝ)
  let D := log L
  let B := cappedAdaptiveB M A
  let ell := cappedAdaptiveEll M A
  let V := cappedAdaptiveV M A
  obtain ⟨lp,b20,ell1,bl,ed,vp,upper⟩ := adaptive_basic_scales M A hm hd range
  have bp : 0<B := by linarith only [b20]
  have b1 : 1≤B := by linarith only [b20]
  have ellp : 0<ell := by linarith only [ell1]
  have dn : 0≤D := by linarith only [hd]
  have logBound : 2*D≤L^δ := by
    have b : D≤(1/2:ℝ)*L^δ := by
      change ‖D‖ ≤ (1/2:ℝ)*‖L^δ‖ at bound
      have h : |D| ≤ (1/2:ℝ)*|L^δ| := by simpa only [Real.norm_eq_abs] using bound
      rw [abs_of_nonneg (rpow_nonneg (show 0≤L from lp.le) δ)] at h
      exact (le_abs_self _).trans h
    linarith only [b]
  rcases le_total (2*D) (L/(B^2*ell)) with branch|branch
  · have eq : V=L/(B^2*ell) := max_eq_right branch
    calc
      V/L = 1/(B^2*ell) := by rw [eq]; field_simp [lp.ne',bp.ne',ellp.ne'] <;> ring
      _ ≤ 1/B := one_div_le_one_div_of_le bp (by
        have h := mul_le_mul_of_nonneg_left ell1 (sq_nonneg B)
        have b := mul_le_mul_of_nonneg_left b1 bp.le
        nlinarith only [h,b])
      _ = B^(-1:ℝ) := by rw [rpow_neg_one,one_div]
      _ ≤ B^(δ-1) := rpow_le_rpow_of_exponent_le b1 (by linarith only [dp])
  · have eq : V=2*D := max_eq_left branch
    calc
      V/L ≤ L^δ/L := by rw [eq]; exact div_le_div_of_nonneg_right logBound lp.le
      _ = L^(δ-1) := by rw [rpow_sub lp,rpow_one]
      _ ≤ B^(δ-1) := rpow_le_rpow_of_nonpos bp bl (by linarith only [d1])

set_option maxHeartbeats 800000 in
/-- The report's lower-speed condition enters here. For every requested
R>=1, the original condition t/(log D)^2 tending to infinity eventually
satisfies the displayed threshold. The t>=D branch uses the checked
logarithmic little-o bound; the t<=D branch keeps ell=log D exactly. -/
theorem capped_actual_adaptive_lower_scales (R : ℝ) (r1 : 1≤R) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      R^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let ell := cappedAdaptiveEll M A
      let f := cappedAdaptiveF M A
      R≤f ∧ 1/ell^2 ≤ cappedAdaptiveKappa M A ∧
        ell^2*f^2 ≤ cappedAdaptiveT M A := by
  have rp : 0<R := zero_lt_one.trans_le r1
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  have et := tendsto_log_atTop.comp dt
  have small := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).bound
    (show 0<1/R^2 by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp small
  filter_upwards [dt.eventually_ge_atTop (max 20 N),et.eventually_ge_atTop R]
    with M hd he
  intro A lower ell f
  let D := log (log (M:ℝ))
  let t := cappedAdaptiveT M A
  let B := cappedAdaptiveB M A
  have d20 : 20≤D := (le_max_left _ _).trans hd
  have dp : 0<D := by linarith only [d20]
  have db : D≤B := le_max_right _ _
  have bp : 0<B := dp.trans_le db
  have rell : R≤ell := he.trans (log_le_log dp db)
  have ellp : 0<ell := rp.trans_le rell
  have tn : 0≤t := (mul_nonneg (sq_nonneg R) (sq_nonneg (log D))).trans lower
  have square : R^2*ell^2≤t := by
    rcases le_total t D with branch|branch
    · have beq : B=D := max_eq_right branch
      have eeq : ell=log D := by change log B=log D; rw [beq]
      simpa only [eeq] using lower
    · have beq : B=t := max_eq_left branch
      have eeq : ell=log t := by change log B=log t; rw [beq]
      have tp : 0<t := dp.trans_le branch
      have h := hN t (((le_max_right _ _).trans hd).trans branch)
      have logs0 : (log t)^2≤(1/R^2)*t := by
        simpa only [rpow_two,rpow_one,Real.norm_eq_abs,
          abs_of_nonneg (sq_nonneg (log t)),abs_of_pos tp] using h
      have logs : ell^2≤t/R^2 := by
        rw [eeq]
        simpa only [one_div,mul_comm,div_eq_mul_inv,mul_one] using logs0
      have b := (le_div_iff₀ (sq_pos_of_pos rp)).mp logs
      nlinarith only [b]
  have ratio : R^2≤t/ell^2 := (le_div_iff₀ (sq_pos_of_pos ellp)).mpr square
  have rf : R≤f := le_min rell (le_sqrt_of_sq_le ratio)
  have fp : 0<f := rp.trans_le rf
  have fe : f≤ell := min_le_left _ _
  have bound : f^2≤t/ell^2 := by
    have h := pow_le_pow_left₀ fp.le (show f≤sqrt (t/ell^2) from min_le_right _ _) 2
    rwa [sq_sqrt (div_nonneg tn (sq_nonneg ell))] at h
  refine ⟨rf,?_,?_⟩
  · exact one_div_le_one_div_of_le (mul_pos ellp fp)
      (by nlinarith only [mul_le_mul_of_nonneg_left fe ellp.le])
  · have b := (le_div_iff₀ (sq_pos_of_pos ellp)).mp bound
    nlinarith only [b]

/-- The remaining small f,kappa ratios in §3. The explicit threshold is
eventually supplied by precisely t/(log D)^2 tending to infinity. -/
theorem capped_actual_adaptive_lower_budgets (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      (max 1 (1/ε))^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      cappedAdaptiveKappa M A*cappedAdaptiveEll M A ≤ ε ∧
      (cappedAdaptiveEll M A)^2*cappedAdaptiveF M A ≤ ε*cappedAdaptiveT M A := by
  filter_upwards [capped_actual_adaptive_lower_scales (max 1 (1/ε)) (le_max_left _ _)]
    with M scale
  intro A lower
  let ell := cappedAdaptiveEll M A
  let f := cappedAdaptiveF M A
  let t := cappedAdaptiveT M A
  obtain ⟨rf,kap,square⟩ := scale A lower
  have f1 : 1≤f := (le_max_left _ _).trans rf
  have fp : 0<f := zero_lt_one.trans_le f1
  have fe : f≤ell := min_le_left _ _
  have ellp : 0<ell := fp.trans_le fe
  have tn : 0≤t := (mul_nonneg (sq_nonneg ell) (sq_nonneg f)).trans square
  have inv : 1/f≤ε := (div_le_iff₀ fp).mpr (by
    have h := (div_le_iff₀ ep).mp ((le_max_right _ _).trans rf)
    linarith only [h])
  constructor
  · have eq : cappedAdaptiveKappa M A*ell=1/f := by
      change (1/(ell*f))*ell=1/f
      field_simp [ellp.ne',fp.ne'] <;> ring
    exact eq.le.trans inv
  · calc
      ell^2*f ≤ t/f := (le_div_iff₀ fp).mpr (by nlinarith only [square])
      _ ≤ ε*t := by simpa only [div_eq_mul_inv,one_div,mul_comm,mul_one] using
        mul_le_mul_of_nonneg_right inv tn

/-- The H-star/P-zero separation in (4), with the original real scales.
The displayed lower threshold follows eventually along the report's
t/(log D)^2 tending to infinity condition. -/
theorem capped_actual_adaptive_profile_separation (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      0<cappedAdaptiveKappa M A ∧ 1<cappedAdaptivePZero M A ∧
        log (cappedAdaptiveHStar M A)/log (cappedAdaptivePZero M A) ≤ ε := by
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (tendsto_log_atTop.comp lt).eventually_ge_atTop 20,
    capped_actual_adaptive_lower_scales 1 le_rfl,
    capped_actual_adaptive_log_power_budget 3 (ε/800) (by norm_num) (by positivity)]
    with M hm hd lowerScale small
  change 20 ≤ log (log (M:ℝ)) at hd
  intro A range lower
  let L := log (M:ℝ)
  let D := log L
  let ell := cappedAdaptiveEll M A
  let f := cappedAdaptiveF M A
  let V := cappedAdaptiveV M A
  obtain ⟨lp,b20,ell1,bl,ed,vp,upper⟩ := adaptive_basic_scales M A hm hd range
  have f1 : 1≤f := (lowerScale A (by simpa only [one_pow,one_mul] using lower)).1
  have fp : 0<f := zero_lt_one.trans_le f1
  have ellp : 0<ell := zero_lt_one.trans_le ell1
  have fe : f≤ell := min_le_left _ _
  have d1 : 1≤D := by linarith only [hd]
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have kap : 0<cappedAdaptiveKappa M A := by
    change 0<1/(ell*f)
    positivity
  have p0 : 1<cappedAdaptivePZero M A := one_lt_rpow
    (by exact_mod_cast (show 1<M by omega)) (div_pos kap (by norm_num))
  have exactRatio : log (cappedAdaptiveHStar M A)/log (cappedAdaptivePZero M A)=
      800*ell^2*f*V/L := by
    change log ((exp V)^(200*ell))/log ((M:ℝ)^((1/(ell*f))/4))=_
    rw [log_rpow (exp_pos V),log_exp,log_rpow mr]
    field_simp [lp.ne',ellp.ne',fp.ne'] <;> ring
  have budget : ell^3*D*V/L ≤ ε/800 := by
    have h := small A range
    change ell^(3:ℝ)*D*V/L ≤ ε/800 at h
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,rpow_natCast] at h
    exact h
  have one : ell^2*f*V/L ≤ ell^3*D*V/L := by
    have first := mul_le_mul_of_nonneg_left fe (sq_nonneg ell)
    have second := mul_le_mul_of_nonneg_left d1 (show 0≤ell^3 by positivity)
    have lePower : ell^2*f ≤ ell^3*D := by nlinarith only [first,second]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right lePower vp.le) lp.le
  refine ⟨kap,p0,?_⟩
  rw [exactRatio]
  have scaled := mul_le_mul_of_nonneg_left (one.trans budget) (by norm_num : (0:ℝ)≤800)
  convert scaled using 1 <;> ring

/-!
Stable source checkpoint for the parent CI handoff:

* §3, lines 68–85: `capped_actual_adaptive_source_exceptions` applies
  the actual high-Omega and full smooth-profile deletions, including their
  union's full capped price, retained N>=M^(1/5), and the source and target
  penalty bounds in (5). The target interval has its original arbitrary shift.
* §3 (4), lines 43–62: the scale, fixed-power, V, lower-scale and profile
  separation declarations express the original adaptive limits as uniform
  eventual inequalities. The lower-speed input is an explicit threshold on
  t/(log D)^2, rather than an assumed analytic error bound.
* The separately displayed reciprocal-smooth-label Rankin inequality,
  lines 74–83, is not exported. Its row application uses the existing
  full-smooth-part moment as recorded above; that implementation departure
  must be included in the parent's written-proof audit.

Remaining original source applications: the external full-atom reciprocal
mass at §3, lines 63–66; rare-marker sieve capacities at §4 (8), lines
103–111; the actual source payments and full-rank exclusions in §§5–8;
and the capacities, disjoint source resources and discarded-price
integration at §9, lines 209–234. No capped upper-strip endpoint follows
from this file alone. Both research problems remain open.

Only source inspection was performed. Compilation, all imported dependency
checks and foundational audit remain parent-owned CI obligations. The
three earlier capped candidates and the integer-uniform work were not
edited while preparing this candidate.
-/

private theorem capped_external_reciprocal_levels (p K : ℕ) (pp : p.Prime) :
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
        <;> ring
      simpa only [Nat.succ_eq_add_one,add_assoc,step] using ih
  have tail : 0 ≤ (1:ℝ)/((p:ℝ)^K*((p:ℝ)-1)) :=
    div_nonneg zero_le_one (mul_nonneg (pow_nonneg p0.le _) (sub_nonneg.mpr p1.le))
  linarith only [ident K,tail]

/-- §3: reciprocal mass of external full prime-power atoms at an actual
cutoff in the adaptive range. The second and higher levels cost at most 1/U. -/
theorem capped_actual_external_full_atom_mass (M U : ℕ) (B : ℝ)
    (hu : 2 ≤ U) (um : U ≤ M) (ell : 1 ≤ log B) (bp : 0 < B)
    (uLog : 1 ≤ log (U:ℝ))
    (scale : log (M:ℝ) ≤ (2*B^2*log B)*log (U:ℝ)) :
    (∑ p ∈ primesTo M \ primesTo U, ∑ j ∈ Icc 1 (Nat.log p M),
      (1:ℝ)/(p:ℝ)^j) ≤ 15*log B := by
  classical
  let P := primesTo M \ primesTo U
  have sub : primesTo U ⊆ primesTo M := fun p hp =>
    mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (mem_range.mp (mem_filter.mp hp).1)
      (Nat.add_le_add_right um 1)),(mem_filter.mp hp).2⟩
  have band := (abs_le.mp (prime_reciprocal_band_estimate U M hu um)).2
  have cut := sum_sdiff (f := fun p : ℕ => 1/(p:ℝ)) sub
  have first : (∑ p ∈ P, 1/(p:ℝ)) ≤
      log (log (M:ℝ))-log (log (U:ℝ))+10/log (U:ℝ) := by
    change (∑ p ∈ P, 1/(p:ℝ)) + (∑ p ∈ primesTo U, 1/(p:ℝ)) = _ at cut
    linarith only [band,cut]
  have uu : 0 < (U:ℝ) := Nat.cast_pos.mpr (by omega)
  have ul : 0 < log (U:ℝ) := zero_lt_one.trans_le uLog
  have ml : 0 < log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M by omega))
  have ep : 0 < log B := zero_lt_one.trans_le ell
  have logCmp := log_le_log ml scale
  rw [log_mul (by positivity : 2*B^2*log B ≠ 0) ul.ne',
    log_mul (by positivity : 2*B^2 ≠ 0) ep.ne',
    log_mul (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero _ bp.ne'),log_pow] at logCmp
  norm_num at logCmp
  have firstBound : (∑ p ∈ P, 1/(p:ℝ)) ≤ 14*log B := by
    have lu : 10/log (U:ℝ) ≤ 10 := (div_le_iff₀ ul).mpr (by linarith only [uLog])
    have l2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have le := log_le_sub_one_of_pos ep
    linarith only [first,logCmp,lu,l2,le,ell]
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
      (∑ j ∈ Icc 1 (Nat.log p M), (1:ℝ)/(p:ℝ)^j) ≤
        1/(p:ℝ)+1/((p:ℝ)*(p-1)) := by
    rw [← Nat.Ico_succ_right, sum_Ico_eq_sum_range]
    simp only [Nat.succ_sub_one,add_comm 1]
    have eq : 1/((p:ℝ)-1) = 1/(p:ℝ)+1/((p:ℝ)*(p-1)) := by
      field_simp [(Nat.cast_pos.mpr (pp p hp).pos : (0:ℝ)<p).ne',
        sub_ne_zero.mpr (ne_of_gt (show (1:ℝ)<p by exact_mod_cast (pp p hp).one_lt))]
      <;> ring
    exact (capped_external_reciprocal_levels p _ (pp p hp)).trans_eq eq
  have tail : (∑ p ∈ P, 1/((p:ℝ)*(p-1))) ≤ 1/(U:ℝ) := by
    refine (sum_le_sum_of_subset_of_nonneg hi (fun p hp _ => ?_)).trans ?_
    · have hp' : (1:ℝ) ≤ p := by exact_mod_cast (show 1≤p by have := (mem_Ico.mp hp).1; omega)
      exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hp'))
    let f := fun p : ℕ => -(1/((p:ℝ)-1))
    have step : ∀ p ∈ Ico (U+1) (M+1), 1/((p:ℝ)*(p-1)) = f (p+1)-f p := by
      intro p hp
      have h : (1:ℝ)<p := by exact_mod_cast (show 1<p by have := (mem_Ico.mp hp).1; omega)
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      field_simp [(show (0:ℝ)<p by linarith).ne', (sub_pos.mpr h).ne'] <;> ring
    rw [sum_congr rfl step, sum_Ico_sub f (Nat.add_le_add_right um 1)]
    simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_sub_neg]
    exact sub_le_self _ (by positivity)
  have tail1 : 1/(U:ℝ) ≤ log B := (div_le_one_of_le₀ (by exact_mod_cast (show 1≤U by omega)) uu.le).trans ell
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib]
  linarith only [firstBound,tail,tail1]

/-- §3: the external atom mass is logarithmic on the actual adaptive cutoff. -/
theorem capped_actual_adaptive_external_mass :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      let U := cappedAdaptiveU M A
      (∑ p ∈ primesTo M \ primesTo U, ∑ j ∈ Icc 1 (Nat.log p M),
        (1:ℝ)/(p:ℝ)^j) ≤ 15*cappedAdaptiveEll M A := by
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),
    (tendsto_log_atTop.comp lt).eventually_ge_atTop 20,
    capped_actual_adaptive_V_budget 1 (by norm_num)] with M hm hd vBound
  intro A range U
  change 20 ≤ log (log (M:ℝ)) at hd
  let L := log (M:ℝ)
  let B := cappedAdaptiveB M A
  let ell := cappedAdaptiveEll M A
  let V := cappedAdaptiveV M A
  obtain ⟨lp,b20,ell1,_,_,_,_⟩ := adaptive_basic_scales M A hm hd range
  obtain ⟨up,ulog,_⟩ := adaptive_cutoff_log M A hd
  have bp : 0 < B := by linarith only [b20]
  have ep : 0 < log B := zero_lt_one.trans_le ell1
  have ul1 : 1 ≤ log (U:ℝ) := (by norm_num : (1:ℝ) ≤ 20).trans ulog
  have u2 : 2 ≤ U := by
    have lu : (U:ℝ) ≥ 2 := by
      have h := log_le_sub_one_of_pos (Nat.cast_pos.mpr up)
      linarith only [h,ulog]
    exact_mod_cast lu
  have vL : V ≤ L := by
    have h := (div_le_iff₀ lp).mp (vBound A range)
    simpa only [one_mul] using h
  have um : U ≤ M := by
    have h := (Nat.floor_le (exp_pos V).le).trans (exp_le_exp.mpr vL)
    change (U:ℝ) ≤ exp (log (M:ℝ)) at h
    rw [exp_log (Nat.cast_pos.mpr (by omega))] at h
    exact_mod_cast h
  have expV : exp V ≤ 2*(U:ℝ) := by
    have h := Nat.lt_floor_add_one (exp V)
    change exp V < (U:ℝ)+1 at h
    have hu : (1:ℝ) ≤ U := by exact_mod_cast up
    linarith only [h,hu]
  have logV := log_le_log (exp_pos V) expV
  rw [log_exp, log_mul (by norm_num : (2:ℝ) ≠ 0) (Nat.cast_pos.mpr up).ne'] at logV
  have log2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have Vlog : V ≤ 2*log (U:ℝ) := by linarith only [logV,log2,ulog]
  have hv : L/(B^2*log B) ≤ V := le_max_right _ _
  have ramp := (div_le_iff₀ (mul_pos (sq_pos_of_pos bp) ep)).mp (hv.trans Vlog)
  have scale : log (M:ℝ) ≤ (2*B^2*log B)*log (U:ℝ) :=
    ramp.trans_eq (by ring)
  exact capped_actual_external_full_atom_mass M U B u2 um ell1 bp ul1 scale

end
end Erdos708
