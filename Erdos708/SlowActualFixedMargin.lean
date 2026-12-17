import Erdos708.SlowActualRetainedOverloads
import Erdos708.SlowActualGlobalPayment
import Erdos708.SlowActualPools
import Erdos708.SlowActualRetentionLimits

namespace Erdos708
open Finset Filter
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§8, final paragraph.  Choose one actual pool and use it both for source
pruning and the regular second maximum.  Restore all retained saturated
rows and all retained unsaturated rows below the overload margin before
applying the global boundary restoration.

The five final error allocations are the original source retention,
overload deletions, saturation error, relative error times the improved
penalty, and the second-maximum error.  Each is at most ε/5 times the
original source size.  The remaining δ times the source size is the
fixed-margin allowance in the written proof.

Candidate pending GitHub CI compilation and foundational audit.
-/

private theorem slow_fixed_margin_sum_union_le
    (S T : Finset ℕ) (Z : ℕ → ℝ) (zn : ∀ a, 0 ≤ Z a) :
    (∑ a ∈ S∪T, Z a) ≤ (∑ a ∈ S, Z a)+(∑ a ∈ T, Z a) := by
  classical
  have identity := sum_union_inter (s₁:=S) (s₂:=T) (f:=Z)
  have positive : 0 ≤ ∑ a ∈ S∩T, Z a := sum_nonneg fun a _ => zn a
  linarith only [identity,positive]

set_option maxHeartbeats 2000000 in
/-- §8, final paragraph: the actual capped fixed-margin dual inequality,
uniformly in the original deficit range and in every target shift. -/
theorem slow_eventual_actual_fixed_margin
    (δ ε : ℝ) (dp : 0 < δ) (du : δ ≤ 1) (ep : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (s M : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → 2*A.card ≤ M → A.Nonempty →
      Real.exp x-1 = Real.log ((M:ℝ)/A.card) →
      Real.exp x-1 ≤ 2*Real.log (Real.log (M:ℝ)) →
      (∀ p, 0 ≤ z p) → (∀ p ∈ primesTo M, z p ≤ 1) →
      0 ≤ objective A (window s M) (slowActualLoad M z) →
      objective A (window s M) (slowActualLoad M z) ≤ (2+δ+ε)*(A.card:ℝ) := by
  classical
  let τ := ε/5
  have tp : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨C₀,K,Csig,c7,kp,csp,csb,witness⟩ :=
    slow_eventual_actual_retained_overloads δ τ dp du tp
  let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
  let r := min (1/2) (τ/(4*K))
  let J := 20*Real.exp (9/10)*(Real.exp 1*8+1)
  have cp : 0 < C := Real.exp_pos _
  have rp : 0 < r := lt_min (by norm_num) (by positivity)
  have jp : 0 < J := by dsimp [J]; positivity
  filter_upwards [witness,slow_eventual_actual_prime_pools τ tp,
    slow_eventual_actual_retained_long_scale,slow_eventual_boundary_cutoff_scales,
    slow_eventual_actual_source_cutoff,
    slow_eventual_rare_boundary_error 0 0 C r 1 le_rfl le_rfl cp.le rp,
    eventually_ge_atTop (21:ℝ),eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (C₀/δ),eventually_ge_atTop (J/τ)] with
    x overloads pools long boundary cutoff errors x21 xe xd xJ
  intro s M A z src half ne deficit range zn zu good
  let L := Real.log (M:ℝ)
  let B := Real.exp x
  let Ureal := Real.exp (L/B^3)
  let U := ⌊Ureal⌋₊
  let profile := slowActualProfile U
  let core := slowActualLoad U z
  let Z := slowActualLoad M z
  let Q := (primesTo M).filter (fun p => U < p)
  let P := Q.filter (fun p => 1/x^2 < z p)
  let Y := fun a => core (profile a)+(P.filter (· ∣ a)).sum z
  let P₀ := Real.exp (L*(1/x^2)/4)
  let κ := 1/x^2
  let k := ⌈2*x^2⌉₊
  let η := 2*Real.exp (-(B-1)/(4*(k:ℝ)))+
    (⌊1/κ^2⌋₊+1 : ℕ)*(1/B+1/P₀)
  let n := (A.card:ℝ)
  have nn : 0 ≤ n := Nat.cast_nonneg _
  have mp : 1 < M := by have np := Finset.card_pos.mpr ne; omega
  have mp0 : 0 < M := by omega
  have lp : 0 < L := Real.log_pos (by exact_mod_cast mp)
  have xp : 0 < x := by linarith only [x21]
  have x1 : 1 ≤ x := by linarith only [x21]
  have bp : 0 < B := Real.exp_pos _
  have b1 : 1 ≤ B := Real.one_le_exp xp.le
  have logx : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) xe
    simpa only [Real.log_exp] using h
  have price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1 :=
    fun p pm => ⟨zn p,zu p pm⟩
  have nonneg (a : ℕ) : 0 ≤ Z a := by
    change 0 ≤ ∑ p ∈ primesTo M, min (z p*(a.factorization p:ℝ)) 1
    exact sum_nonneg fun p _ =>
      le_min (mul_nonneg (zn p) (Nat.cast_nonneg _)) zero_le_one
  obtain ⟨um,hu,ul⟩ := cutoff M mp range
  have up : 0 < U := lt_of_lt_of_le (by decide : 0 < 2) hu
  have hu4 : 4 ≤ U := by
    have h := Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr up : (0:ℝ) < U)
    have real4 : (4:ℝ) ≤ U := by linarith only [ul,h]
    exact_mod_cast real4
  have upper : (U:ℝ) ≤ Ureal := Nat.floor_le (Real.exp_pos _).le
  obtain ⟨E,es,rare,_rareSmall,poolQ,poolP,_regular,second⟩ :=
    pools s M A z src half ne deficit range price good
  have rareMass : reciprocalMass E ≤ η := rare.le
  have massQ : reciprocalMass Q ≤ 5*x := by
    linarith only [poolQ,xp]
  have massP : reciprocalMass P ≤ 7*Real.log x := by
    linarith only [poolP,logx]
  have data := overloads s M A E z src half ne deficit range zn zu good
    es rareMass massQ massP
  let Dret := A.filter (fun a => (profile a)^2 ≤ M ∧
    ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
  let O := A.filter (fun a => core (profile a) < 1 ∧ 2+δ < Z a)
  obtain ⟨retSub,retLoss,penalty,_rankPos,_rankBound,T,tover,tret,overLoss,rows⟩ := data
  let Sat := Dret.filter (fun a => 1 ≤ core (profile a))
  let Low := Dret.filter (fun a => core (profile a) < 1 ∧ Z a ≤ 2+δ)
  let D := (Sat∪T)∪Low
  have dret (a : ℕ) (ad : a ∈ Dret) :
      (profile a)^2 ≤ M ∧ ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a :=
    (mem_filter.mp ad).2
  have restoredSub : D ⊆ Dret := by
    intro a ad
    rcases mem_union.mp ad with ast|al
    · rcases mem_union.mp ast with as'|at'
      · exact (mem_filter.mp as').1
      · exact tret at'
    · exact (mem_filter.mp al).1
  have sub : D ⊆ A := restoredSub.trans retSub
  have retained (a : ℕ) (ad : a ∈ D) :
      (slowActualProfile U a)^2 ≤ M ∧
        ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a := dret a (restoredSub ad)
  have longData (a : ℕ) (ad : a ∈ D) :
      Real.exp (200*x*Real.log (U:ℝ))^2 ≤ (M:ℝ)/profile a :=
    long M a mp (mem_Ioc.mp (src (sub ad))).1 range (retained a ad).1
  let H := (D.filter (fun a => core (profile a) < 1)).filter (fun a => 2+δ < Z a)
  have selected (a : ℕ) (ah : a ∈ H) : a ∈ T := by
    obtain ⟨au,over⟩ := mem_filter.mp ah
    obtain ⟨ad,unsat⟩ := mem_filter.mp au
    rcases mem_union.mp ad with ast|al
    · rcases mem_union.mp ast with as'|at'
      · exact False.elim ((not_lt_of_ge (mem_filter.mp as').2) unsat)
      · exact at'
    · exact False.elim ((not_lt_of_ge (mem_filter.mp al).2.2) over)
  have overData (a : ℕ) (ah : a ∈ H) : 2 < Y a := by
    obtain ⟨_over,_su,_hs,_sf,_total,_sig,_lower,_approx,yover,
      _res,_realRes,_fac,_prod,_single,_product,_geometry⟩ := rows a (selected a ah)
    change 2+δ/2 < Y a at yover
    have margin : (2:ℝ) < 2+δ/2 := by linarith only [dp]
    exact margin.trans yover
  have geometryData (a : ℕ) (ah : a ∈ H) :
      (E.filter (· ∣ a)).card ≤ 1 ∧
      (P.filter (· ∣ a)).prod id ≤ M/profile a/U^4200 ∧
      ∀ e ∈ E, e ∣ a → ∀ p ∈ (P\E).filter (· ∣ a),
        (M/profile a/U^4200)*p < (((P\E).filter (· ∣ a)).prod id)^2 := by
    obtain ⟨_over,_su,_hs,_sf,_total,_sig,_lower,_approx,_yover,
      _res,_realRes,_fac,_prod,single,product,geometry⟩ := rows a (selected a ah)
    exact ⟨single,product,geometry⟩
  have tail : C₀/x ≤ δ := by
    apply (div_le_iff₀ xp).mpr
    have h := (div_le_iff₀ dp).mp xd
    linarith only [h]
  have approxData (a : ℕ) (ah : a ∈ H) : Z a ≤ Y a+δ := by
    obtain ⟨_over,_su,_hs,_sf,_total,_sig,_lower,approx,_yover,
      _res,_realRes,_fac,_prod,_single,_product,_geometry⟩ := rows a (selected a ah)
    change Z a ≤ Y a+C₀/x at approx
    exact approx.trans (add_le_add_left tail (Y a))
  have scalesData (a : ℕ) (ah : a ∈ H) :
      (U:ℝ)^2 ≤ (M:ℝ)/profile a ∧ P₀^3 ≤ (M:ℝ)/profile a := by
    have ad : a ∈ D := (mem_filter.mp (mem_filter.mp ah).1).1
    have ap : 0 < a := (mem_Ioc.mp (src (sub ad))).1
    have hp : 0 < profile a := (slowActualProfile_spec U a ap).1
    have h := boundary M (profile a) U mp hp (retained a ad).1 up range upper
    exact ⟨h.1,h.2.1⟩
  have sieve : Real.exp (200*x*Real.log (U:ℝ)) ≤ P₀ := by
    have h := boundary M 1 U mp (by decide) (by simpa using mp.le) up range upper
    exact h.2.2
  have deletedSub : A\D ⊆ (A\Dret)∪(O\T) := by
    intro a ha
    obtain ⟨aa,notD⟩ := mem_sdiff.mp ha
    by_cases ar : a ∈ Dret
    · have unsat : core (profile a) < 1 := by
        apply lt_of_not_ge
        intro sat
        exact notD (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨ar,sat⟩)))
      have over : 2+δ < Z a := by
        apply lt_of_not_ge
        intro low
        exact notD (mem_union_right _ (mem_filter.mpr ⟨ar,unsat,low⟩))
      have notT : a ∉ T := fun at' =>
        notD (mem_union_left _ (mem_union_right _ at'))
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨aa,unsat,over⟩,notT⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨aa,ar⟩)
  have retSmall : (∑ a ∈ A\Dret, Z a) ≤ τ*n := by
    have qsmall : min 1 (τ/5) ≤ τ :=
      (min_le_right _ _).trans (by linarith only [tp])
    exact retLoss.trans (mul_le_mul_of_nonneg_right qsmall nn)
  have deleted : (∑ a ∈ A\D, Z a) ≤ 2*τ*n := by
    have subsetBound := sum_le_sum_of_subset_of_nonneg deletedSub (fun a _ _ => nonneg a)
    have unionBound := slow_fixed_margin_sum_union_le (A\Dret) (O\T) Z nonneg
    linarith only [subsetBound,unionBound,retSmall,overLoss]
  let α₀ := 5*Real.exp (9/10)*Real.exp (-90*x)
  let α := α₀+72*C*reciprocalMass E
  have massn : 0 ≤ reciprocalMass E := sum_nonneg fun p _ => by positivity
  have an : 0 ≤ α := by dsimp only [α,α₀]; positivity
  have err := errors L 0 0 lp range (by simp) (by simp)
  have weighted : x*(α₀+72*C*η) ≤ r := by
    simpa only [pow_one] using err.2
  have comparison : α ≤ α₀+72*C*η :=
    add_le_add_left (mul_le_mul_of_nonneg_left rareMass (by positivity)) _
  have weightedAlpha : x*α ≤ r :=
    (mul_le_mul_of_nonneg_left comparison xp.le).trans weighted
  have small : α ≤ 1/2 := by
    have bound : r ≤ (1/2:ℝ) := min_le_left _ _
    calc
      α = 1*α := by ring
      _ ≤ x*α := mul_le_mul_of_nonneg_right x1 an
      _ ≤ r := weightedAlpha
      _ ≤ 1/2 := bound
  have relative : 4*α*(K*n*x) ≤ τ*n := by
    have bound : r ≤ τ/(4*K) := min_le_right _ _
    have paid := (le_div_iff₀ (show 0 < 4*K by positivity)).mp bound
    have cost := mul_le_mul_of_nonneg_left weightedAlpha (show 0 ≤ 4*K by positivity)
    have coefficient : 4*K*(x*α) ≤ τ := by nlinarith only [cost,paid]
    calc
      4*α*(K*n*x) = (4*K*(x*α))*n := by ring
      _ ≤ τ*n := mul_le_mul_of_nonneg_right coefficient nn
  have entropy : Real.exp 1*8+B-1 ≤ (Real.exp 1*8+1)*B := by
    have scaled := mul_le_mul_of_nonneg_left b1
      (show 0 ≤ Real.exp 1*8 by positivity)
    linarith only [scaled]
  have decay : Real.exp (-90*x)*B ≤ Real.exp (-x) := by
    change Real.exp (-90*x)*Real.exp x ≤ Real.exp (-x)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [xp])
  have satSmall : J*Real.exp (-x) ≤ τ := by
    have threshold := (div_le_iff₀ tp).mp xJ
    have xb : x ≤ B := by linarith only [Real.add_one_le_exp x]
    have bound : J ≤ τ*B := by
      linarith only [threshold,mul_le_mul_of_nonneg_left xb tp.le]
    calc
      J*Real.exp (-x) = J/B := by dsimp only [B]; rw [Real.exp_neg]; ring
      _ ≤ τ := (div_le_iff₀ bp).mpr bound
  have satCoefficient : 4*α₀*(Real.exp 1*8+B-1) ≤ τ := by
    calc
      _ ≤ 4*α₀*((Real.exp 1*8+1)*B) :=
        mul_le_mul_of_nonneg_left entropy (by dsimp only [α₀]; positivity)
      _ = J*(Real.exp (-90*x)*B) := by dsimp only [J,α₀]; ring
      _ ≤ J*Real.exp (-x) := mul_le_mul_of_nonneg_left decay jp.le
      _ ≤ τ := satSmall
  let satErr := 4*α₀*(n*(Real.exp 1*8+Real.log ((M:ℝ)/A.card)))
  have saturation : satErr ≤ τ*n := by
    calc
      satErr = (4*α₀*(Real.exp 1*8+B-1))*n := by
        dsimp only [satErr]
        rw [← deficit]
        ring
      _ ≤ τ*n := mul_le_mul_of_nonneg_right satCoefficient nn
  have paid := slow_actual_global_boundary_restoration A D P E s M U x τ δ P₀
    (K*n*x) (2*τ*n) z mp0 hu4 um ul x21 tp.le dp.le zn price
    (filter_subset _ _) es src sub half ne good retained longData second sieve
    overData geometryData approxData scalesData small penalty deleted
  change objective A (window s M) Z ≤
    2*n+satErr+4*α*(K*n*x)+(τ+δ)*n+2*τ*n at paid
  have allocation : 2*n+τ*n+τ*n+(τ+δ)*n+2*τ*n = (2+δ+ε)*n := by
    dsimp only [τ]
    ring
  change objective A (window s M) Z ≤ (2+δ+ε)*n
  linarith only [paid,saturation,relative,allocation]

/-- §1 (1), obtained by sending the fixed margin to zero after the
uniform x-limit in §8.  This statement concerns the actual capped load. -/
theorem slow_eventual_actual_capped_dual (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (s M : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → 2*A.card ≤ M → A.Nonempty →
      Real.exp x-1 = Real.log ((M:ℝ)/A.card) →
      Real.exp x-1 ≤ 2*Real.log (Real.log (M:ℝ)) →
      (∀ p, 0 ≤ z p) → (∀ p ∈ primesTo M, z p ≤ 1) →
      objective A (window s M) (slowActualLoad M z) ≤ (2+ε)*(A.card:ℝ) := by
  let δ := min 1 (ε/2)
  have dp : 0 < δ := lt_min zero_lt_one (by positivity)
  have du : δ ≤ 1 := min_le_left _ _
  filter_upwards [slow_eventual_actual_fixed_margin δ (ε/2) dp du (by positivity)] with x fixed
  intro s M A z src half ne deficit range zn zu
  by_cases good : 0 ≤ objective A (window s M) (slowActualLoad M z)
  · have h := fixed s M A z src half ne deficit range zn zu good
    have bound : 2+δ+ε/2 ≤ 2+ε := by
      have small : δ ≤ ε/2 := min_le_right _ _
      linarith only [small]
    exact h.trans (mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg _))
  · exact (le_of_not_ge good).trans (by positivity)

end
end Erdos708
