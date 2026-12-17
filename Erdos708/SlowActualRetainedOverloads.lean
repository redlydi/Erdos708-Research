import Erdos708.SlowActualRetentionLimits
import Erdos708.SlowActualPruning
import Erdos708.SlowActualSurvivors

namespace Erdos708
open Finset Filter
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§3 (retention), §5 (8) and both rank prunings, §6 (9), and §7.
The supplied E is the same rare pool throughout.  Its hypotheses are the
quantitative output of §4, with the two reciprocal-mass bounds enlarged
to 5*x and 7*log x.  The five full-price exceptions each receive
min (1, ε/5) times the original source size.

The deleted-price conclusion concerns only the original unsaturated
overloads.  Rows below the overload threshold are handled by their
excess in the subsequent payment argument.

Candidate pending GitHub CI compilation and foundational audit.
-/

private theorem slow_actual_overload_deletion_step
    (O T X : Finset ℕ) (Z : ℕ → ℝ) (zn : ∀ a, 0 ≤ Z a) :
    (∑ a ∈ O\(T\X), Z a) ≤ (∑ a ∈ O\T, Z a)+(∑ a ∈ X, Z a) := by
  classical
  have sub : O\(T\X) ⊆ (O\T)∪X := by
    intro a ha
    obtain ⟨ao,notTX⟩ := mem_sdiff.mp ha
    by_cases at' : a ∈ T
    · apply mem_union_right
      by_contra notX
      exact notTX (mem_sdiff.mpr ⟨at',notX⟩)
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ao,at'⟩)
  have union : (∑ a ∈ (O\T)∪X, Z a) ≤
      (∑ a ∈ O\T, Z a)+(∑ a ∈ X, Z a) := by
    have identity := sum_union_inter (s₁:=O\T) (s₂:=X) (f:=Z)
    have positive : 0 ≤ ∑ a ∈ (O\T)∩X, Z a :=
      sum_nonneg fun a _ => zn a
    linarith only [identity,positive]
  exact (sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => zn a)).trans union

set_option maxHeartbeats 2000000 in
/-- §§3–7: one actual surviving overloaded source, using the same
quantitative rare pool and the actual improved unsaturated penalty.
The loss is measured in the full capped price on original overloads. -/
theorem slow_eventual_actual_retained_overloads
    (δ ε : ℝ) (dp : 0 < δ) (du : δ ≤ 1) (ep : 0 < ε) :
    ∃ C₀ K Csig : ℝ, 7 ≤ C₀ ∧ 0 < K ∧ 0 < Csig ∧ Csig+1 ≤ C₀ ∧
      ∀ᶠ x : ℝ in atTop, ∀ (s M : ℕ) (A E : Finset ℕ) (z : ℕ → ℝ),
        A ⊆ window 0 M → 2*A.card ≤ M → A.Nonempty →
        Real.exp x-1 = Real.log ((M:ℝ)/A.card) →
        Real.exp x-1 ≤ 2*Real.log (Real.log (M:ℝ)) →
        (∀ p, 0 ≤ z p) → (∀ p ∈ primesTo M, z p ≤ 1) →
        0 ≤ objective A (window s M) (slowActualLoad M z) →
        let Ureal := Real.exp (Real.log (M:ℝ)/(Real.exp x)^3)
        let U := ⌊Ureal⌋₊
        let profile := slowActualProfile U
        let core := slowActualLoad U z
        let Z := slowActualLoad M z
        let Q := (primesTo M).filter (fun p => U < p)
        let P := Q.filter (fun p => 1/x^2 < z p)
        let Y := fun a => core (profile a)+(P.filter (· ∣ a)).sum z
        let κ := 1/x^2
        let k := ⌈2*x^2⌉₊
        let P₀ := Real.exp (Real.log (M:ℝ)*κ/4)
        let η := 2*Real.exp (-(Real.exp x-1)/(4*(k:ℝ)))+
          (⌊1/κ^2⌋₊+1 : ℕ)*(1/Real.exp x+1/P₀)
        let R := ⌈Csig*Real.log x⌉₊
        let D := A.filter (fun a => (profile a)^2 ≤ M ∧
          ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
        let O := A.filter (fun a => core (profile a) < 1 ∧ 2+δ < Z a)
        E ⊆ P → reciprocalMass E ≤ η →
        reciprocalMass Q ≤ 5*x → reciprocalMass P ≤ 7*Real.log x →
        D ⊆ A ∧ (∑ a ∈ A\D, Z a) ≤ min 1 (ε/5)*(A.card:ℝ) ∧
        (∑ b ∈ (window s M).filter (fun b => core (profile b) < 1),
          max (Z b-1) 0) ≤ K*(A.card:ℝ)*x ∧
        0 < R ∧ (R:ℝ) ≤ C₀*Real.log x ∧
        ∃ T : Finset ℕ, T ⊆ O ∧ T ⊆ D ∧
          (∑ a ∈ O\T, Z a) ≤ ε*(A.card:ℝ) ∧
          ∀ a ∈ T,
            let W := Q.filter (· ∣ a/profile a)
            let S := P.filter (· ∣ a/profile a)
            2+δ < Z a ∧ core (profile a) < 1 ∧ (profile a)^2 ≤ M ∧
            (∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) ∧
            (W.card:ℝ) ≤ C₀*x ∧ S.card ≤ R ∧
            Y a ≤ Z a ∧ Z a ≤ Y a+C₀/x ∧ 2+δ/2 < Y a ∧
            U^4200 ≤ (W\S).prod id ∧
            Ureal^4200 ≤ (((W\S).prod id:ℕ):ℝ) ∧
            (W\S).prod id*S.prod id = a/profile a ∧
            ((S.prod id:ℕ):ℝ) ≤ (M:ℝ)/profile a/Ureal^4200 ∧
            (E.filter (· ∣ a)).card ≤ 1 ∧
            (P.filter (· ∣ a)).prod id ≤ M/profile a/U^4200 ∧
            ∀ e ∈ E, e ∣ a → ∀ p ∈ (P\E).filter (· ∣ a),
              (M/profile a/U^4200)*p < (((P\E).filter (· ∣ a)).prod id)^2 := by
  classical
  let q := min 1 (ε/5)
  have qp : 0 < q := lt_min zero_lt_one (by positivity)
  have q1 : q ≤ 1 := min_le_left _ _
  have qfive : 5*q ≤ ε := by
    have h : q ≤ ε/5 := min_le_right _ _
    linarith only [h]
  obtain ⟨K,kp,unsaturated⟩ := slow_eventual_actual_unsaturated_budget
  obtain ⟨Ctot,ctp,total⟩ := slow_eventual_actual_total_rank_price δ q dp du qp
  let C₁ := max 7 Ctot
  have seven1 : 7 ≤ C₁ := le_max_left _ _
  have tot1 : Ctot ≤ C₁ := le_max_right _ _
  have one1 : 1 ≤ C₁ := by linarith only [seven1]
  have dp2 : 0 < δ/2 := by positivity
  have du2 : δ/2 ≤ 1 := by linarith only [du]
  obtain ⟨Csig,csp,significant⟩ :=
    slow_eventual_actual_significant_rank_price C₁ K (δ/2) q one1 kp dp2 du2 qp
  let C₀ := max C₁ (Csig+1)
  have one0 : C₁ ≤ C₀ := le_max_left _ _
  have seven0 : 7 ≤ C₀ := seven1.trans one0
  have sig0 : Csig+1 ≤ C₀ := le_max_right _ _
  have c1 : 1 ≤ C₀ := by linarith only [seven0]
  have sp : 0 < δ/4 := by positivity
  refine ⟨C₀,K,Csig,seven0,kp,csp,sig0,?_⟩
  filter_upwards [slow_eventual_actual_source_retention q qp,unsaturated,total,
    significant,slow_eventual_actual_low_rank_full_price_reserve C₀ K δ q c1 kp dp du qp,
    slow_eventual_actual_rare_full_price_exclusion C₀ K (δ/4) q c1 kp sp qp,
    slow_eventual_actual_source_cutoff,eventually_ge_atTop (Real.exp 1),
    eventually_ge_atTop (2*C₀/δ)] with x retain budget totalPrune sigPrune reserve rare scales xe xd
  intro s M A E z src half ne deficit range zn zu good
    Ureal U profile core Z Q P Y κ k P₀ η R D O es rareMass massQ massP
  have mp : 1 < M := by have np := Finset.card_pos.mpr ne; omega
  obtain ⟨um,hu,ul⟩ := scales M mp range
  have up : 0 < U := lt_of_lt_of_le (by decide : 0 < 2) hu
  have xp : 0 < x := (Real.exp_pos _).trans_le xe
  have logx : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) xe
    simpa only [Real.log_exp] using h
  have logxp : 0 < Real.log x := by linarith only [logx]
  have price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1 :=
    fun p pm => ⟨zn p,zu p pm⟩
  have nonneg (a : ℕ) : 0 ≤ Z a := by
    change 0 ≤ ∑ p ∈ primesTo M, min (z p*(a.factorization p:ℝ)) 1
    exact sum_nonneg fun p _ =>
      le_min (mul_nonneg (zn p) (Nat.cast_nonneg _)) zero_le_one
  have ps : P ⊆ Q := filter_subset _ _
  have same (a : ℕ) (ap : 0 < a) :
      P.filter (· ∣ a) = P.filter (· ∣ a/profile a) := by
    ext p
    simp only [mem_filter]
    exact and_congr_right fun pp => slow_actual_external_profile_dvd M U a p ap (ps pp)
  have retained := retain s M A z src half ne deficit range price good
  have loss : (∑ a ∈ A\D, Z a) ≤ (A.card:ℝ) := by
    calc
      _ ≤ q*(A.card:ℝ) := retained.2.1
      _ ≤ 1*(A.card:ℝ) := mul_le_mul_of_nonneg_right q1 (Nat.cast_nonneg _)
      _ = _ := one_mul _
  have penalty := budget s M A D z mp src half ne retained.1 deficit range zn zu good
    massQ (fun a ad => ⟨(retained.2.2 a ad).2.1,(retained.2.2 a ad).2.2⟩) loss
  have massP1 : reciprocalMass P ≤ C₁*Real.log x :=
    massP.trans (mul_le_mul_of_nonneg_right seven1 logxp.le)
  have massP0 : reciprocalMass P ≤ C₀*Real.log x :=
    massP1.trans (mul_le_mul_of_nonneg_right one0 logxp.le)
  have massQ0 : reciprocalMass Q ≤ C₀*x :=
    massQ.trans (mul_le_mul_of_nonneg_right (by linarith only [seven0] : 5 ≤ C₀) xp.le)
  have rlower : Csig*Real.log x ≤ (R:ℝ) := Nat.le_ceil _
  have rp : 0 < R := Nat.cast_pos.mp ((mul_pos csp logxp).trans_le rlower)
  have rb : (R:ℝ) ≤ C₀*Real.log x := by
    have upper : (R:ℝ) < Csig*Real.log x+1 := Nat.ceil_lt_add_one (by positivity)
    have unit := mul_le_mul_of_nonneg_left logx (show 0 ≤ (1:ℝ) by norm_num)
    have bound := mul_le_mul_of_nonneg_right sig0 logxp.le
    nlinarith only [upper,unit,bound]
  have tail : C₀/x ≤ δ/2 := by
    apply (div_le_iff₀ xp).mpr
    have h := (div_le_iff₀ dp).mp xd
    linarith only [h]
  have oa : O ⊆ A := filter_subset _ _
  let T₀ := O∩D
  let Xtot := T₀.filter (fun a =>
    Ctot*x < ((Q.filter (· ∣ a/profile a)).card:ℝ))
  let T₁ := T₀\Xtot
  have zeroA : T₀ ⊆ A := fun a ha => oa (mem_inter.mp ha).1
  have oneZero : T₁ ⊆ T₀ := sdiff_subset
  have oneA : T₁ ⊆ A := oneZero.trans zeroA
  have oneD : T₁ ⊆ D := fun a ha => (mem_inter.mp (oneZero ha)).2
  have totalLoss : (∑ a ∈ Xtot, Z a) ≤ q*(A.card:ℝ) := by
    apply totalPrune s M A Xtot z mp src half ne
      ((filter_subset _ _).trans zeroA) deficit range zn zu good massQ
    intro a ax
    obtain ⟨at',high⟩ := mem_filter.mp ax
    obtain ⟨ao,ad⟩ := mem_inter.mp at'
    obtain ⟨su,over⟩ := (mem_filter.mp ao).2
    exact ⟨su,(retained.2.2 a ad).2.1,over,high.le⟩
  have total1 (a : ℕ) (at' : a ∈ T₁) :
      ((Q.filter (· ∣ a/profile a)).card:ℝ) ≤ C₁*x := by
    have bound : ((Q.filter (· ∣ a/profile a)).card:ℝ) ≤ Ctot*x := by
      apply le_of_not_gt
      intro high
      exact (mem_sdiff.mp at').2 (mem_filter.mpr ⟨oneZero at',high⟩)
    exact bound.trans (mul_le_mul_of_nonneg_right tot1 xp.le)
  have approximation (a : ℕ) (at' : a ∈ T₁) : Z a ≤ Y a+C₀/x := by
    have ap : 0 < a := (mem_Ioc.mp (src (oneA at'))).1
    have rank := (total1 a at').trans (mul_le_mul_of_nonneg_right one0 xp.le)
    have h := slow_actual_significant_load_approximation M U a (1/x^2) (C₀*x) z
      ap um (by positivity) price (retained.2.2 a (oneD at')).2.1 rank
    change Z a ≤ Y a+(1/x^2)*(C₀*x) at h
    have eq : (1/x^2)*(C₀*x) = C₀/x := by field_simp [xp.ne'] <;> ring
    rwa [eq] at h
  have overY (a : ℕ) (at' : a ∈ T₁) : 2+δ/2 < Y a := by
    have over := (mem_filter.mp (mem_inter.mp (oneZero at')).1).2.2
    linarith only [over,approximation a at',tail]
  let Xsig := T₁.filter (fun a =>
    Csig*Real.log x < ((P.filter (· ∣ a/profile a)).card:ℝ))
  let T₂ := T₁\Xsig
  have twoOne : T₂ ⊆ T₁ := sdiff_subset
  have twoA : T₂ ⊆ A := twoOne.trans oneA
  have significantLoss : (∑ a ∈ Xsig, Z a) ≤ q*(A.card:ℝ) := by
    apply sigPrune s M A Xsig z mp src ((filter_subset _ _).trans oneA)
      range zn zu massP1 penalty
    intro a ax
    obtain ⟨at',high⟩ := mem_filter.mp ax
    have su := (mem_filter.mp (mem_inter.mp (oneZero at')).1).2.1
    have sf := (retained.2.2 a (oneD at')).2.1
    have over := overY a at'
    have ap : 0 < a := (mem_Ioc.mp (src (oneA at'))).1
    change 2+δ/2 < core (profile a)+(P.filter (· ∣ a)).sum z at over
    rw [same a ap] at over
    exact ⟨su,sf,total1 a at',over,high.le⟩
  have retained2 (a : ℕ) (at' : a ∈ T₂) :
      (profile a)^2 ≤ M ∧ core (profile a) < 1 ∧
      (∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) ∧
      ((Q.filter (· ∣ a/profile a)).card:ℝ) ≤ C₀*x ∧
      (P.filter (· ∣ a/profile a)).card ≤ R ∧ 2+δ < Z a := by
    have a1 := twoOne at'
    have ad := oneD a1
    obtain ⟨su,over⟩ := (mem_filter.mp (mem_inter.mp (oneZero a1)).1).2
    have sig : ((P.filter (· ∣ a/profile a)).card:ℝ) ≤ Csig*Real.log x := by
      apply le_of_not_gt
      intro high
      exact (mem_sdiff.mp at').2 (mem_filter.mpr ⟨a1,high⟩)
    refine ⟨(retained.2.2 a ad).1,su,(retained.2.2 a ad).2.1,
      (total1 a a1).trans (mul_le_mul_of_nonneg_right one0 xp.le),?_,over⟩
    exact_mod_cast sig.trans rlower
  let Xlow := T₂.filter (fun a => (Q.filter (· ∣ a/profile a)).card ≤ R+4200)
  let T₃ := T₂\Xlow
  have threeTwo : T₃ ⊆ T₂ := sdiff_subset
  have threeA : T₃ ⊆ A := threeTwo.trans twoA
  have reserved := reserve s M R A T₂ z mp range rp rb massP0 massQ0 price
    twoA src retained2 penalty
  have lowLoss : (∑ a ∈ Xlow, Z a) ≤ q*(A.card:ℝ) := reserved.1
  let Xrare := T₃.filter (fun a => let S := P.filter (· ∣ a/profile a)
    (2+2*(δ/4) < core (profile a)+S.sum z ∧
      ∃ p ∈ S, p ∈ E ∧ ∃ q ∈ S, q ∈ E ∧ p ≠ q) ∨
    ∃ F ⊆ S\E, ∃ p ∈ F, ∃ e ∈ E, e ∈ S\F ∧
      1+δ/4 < core (profile a)+F.sum z ∧
      (F.prod id)^2 ≤ (M/profile a/U^4200)*p)
  let T := T₃\Xrare
  have finalThree : T ⊆ T₃ := sdiff_subset
  have rareLoss : (∑ a ∈ Xrare, Z a) ≤ q*(A.card:ℝ) := by
    apply rare s M R A T₃ E z mp um hu ul range rb massP0 es rareMass zn price
      threeA src _ penalty
    intro a at'
    obtain ⟨hs,su,sf,total,sig,over⟩ := retained2 a (threeTwo at')
    obtain ⟨res,realRes,fac,prod⟩ := reserved.2 a at'
    exact ⟨su,sf,total,sig,res,fac⟩
  have initialLoss : (∑ a ∈ O\T₀, Z a) ≤ q*(A.card:ℝ) := by
    apply le_trans _ retained.2.1
    apply sum_le_sum_of_subset_of_nonneg _ (fun a _ _ => nonneg a)
    intro a ha
    obtain ⟨ao,notT⟩ := mem_sdiff.mp ha
    refine mem_sdiff.mpr ⟨oa ao,?_⟩
    intro ad
    exact notT (mem_inter.mpr ⟨ao,ad⟩)
  have deleted : (∑ a ∈ O\T, Z a) ≤ ε*(A.card:ℝ) := by
    have step1 := slow_actual_overload_deletion_step O T₀ Xtot Z nonneg
    have step2 := slow_actual_overload_deletion_step O T₁ Xsig Z nonneg
    have step3 := slow_actual_overload_deletion_step O T₂ Xlow Z nonneg
    have step4 := slow_actual_overload_deletion_step O T₃ Xrare Z nonneg
    change (∑ a ∈ O\T₁, Z a) ≤ _ at step1
    change (∑ a ∈ O\T₂, Z a) ≤ _ at step2
    change (∑ a ∈ O\T₃, Z a) ≤ _ at step3
    change (∑ a ∈ O\T, Z a) ≤ _ at step4
    have allocation := mul_le_mul_of_nonneg_right qfive (Nat.cast_nonneg A.card : (0:ℝ) ≤ A.card)
    linarith only [step1,step2,step3,step4,initialLoss,totalLoss,significantLoss,
      lowLoss,rareLoss,allocation]
  have finalOne : T ⊆ T₁ := finalThree.trans (threeTwo.trans twoOne)
  have finalO : T ⊆ O := fun a ha => (mem_inter.mp (oneZero (finalOne ha))).1
  refine ⟨retained.1,retained.2.1,penalty,rp,rb,T,finalO,finalOne.trans oneD,deleted,?_⟩
  intro a at' W S
  have a3 := finalThree at'
  have a2 := threeTwo a3
  have a1 := twoOne a2
  obtain ⟨hs,su,sf,total,sig,over⟩ := retained2 a a2
  obtain ⟨res,realRes,fac,prod⟩ := reserved.2 a a3
  have ap : 0 < a := (mem_Ioc.mp (src (oneA a1))).1
  have am : a ≤ M := by simpa only [zero_add] using (mem_Ioc.mp (src (oneA a1))).2
  have yover := overY a a1
  have quotientOver : 2+2*(δ/4) < core (profile a)+S.sum z := by
    have h := yover
    change 2+δ/2 < core (profile a)+(P.filter (· ∣ a)).sum z at h
    rw [same a ap] at h
    change 2+2*(δ/4) < core (profile a)+(P.filter (· ∣ a/profile a)).sum z
    linarith only [h]
  have clean : ¬((2+2*(δ/4) < core (profile a)+S.sum z ∧
        ∃ p ∈ S, p ∈ E ∧ ∃ q ∈ S, q ∈ E ∧ p ≠ q) ∨
      ∃ F ⊆ S\E, ∃ p ∈ F, ∃ e ∈ E, e ∈ S\F ∧
        1+δ/4 < core (profile a)+F.sum z ∧
        (F.prod id)^2 ≤ (M/profile a/U^4200)*p) := by
    intro bad
    exact (mem_sdiff.mp at').2 (mem_filter.mpr ⟨a3,bad⟩)
  have geometry := slow_actual_rare_survivor_geometry M U a P E (δ/4) z
    ap am up sp ps es price res fac quotientOver clean
  have lower : Y a ≤ Z a := (slow_actual_profile_load M U a P z um ap price ps).1
  exact ⟨over,su,hs,sf,total,sig,lower,approximation a a1,yover,
    res,realRes,fac,prod,geometry.1,geometry.2.1,geometry.2.2⟩

end
end Erdos708
