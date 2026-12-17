import Erdos708.CappedAdaptiveLowRankExclusion
import Erdos708.CappedAdaptiveSignificantRank

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §7 assembled: except for εn in full source price, retained
overloaded unsaturated rows have bounded significant rank and enough
actual insignificant full-atom product for the §8 banks. -/
theorem capped_actual_adaptive_rank_survivors (δ ε : ℝ)
    (dp : 0<δ) (du : δ≤1) (ep : 0<ε) :
    ∃ Speed Full Sig : ℝ, 1≤Speed ∧ 0<Full ∧ 0<Sig ∧
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
      0≤objective A (window s M) (cappedActualLoad M z) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      Speed^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let B := cappedAdaptiveB M A
      let U := cappedAdaptiveU M A
      let ell := cappedAdaptiveEll M A
      let κ := cappedAdaptiveKappa M A
      ∀ T : Finset ℕ, T⊆A →
      (∀ b∈T,
        let h := slowActualProfile U b
        cappedAdaptiveOmega M b≤cappedAdaptiveRankConstant*B ∧
        (M:ℝ)^(1/5:ℝ)≤(M:ℝ)/h ∧
        cappedActualLoad M z h<1 ∧ 2+δ<cappedActualLoad M z b) →
      ∃ V⊆T, (∑ b∈T\V,cappedActualLoad M z b)≤ε*(A.card:ℝ) ∧
        ∀ b∈V,
          let O := cappedActualExternalAtoms M U b
          let S := cappedActualSignificantAtoms M U b κ z
          (O.card:ℝ)≤Full*ell ∧ (S.card:ℝ)≤Sig*log ell ∧
          U^4200≤(O\S).prod cappedActualAtomValue := by
  classical
  have ep3 : 0<ε/3 := by positivity
  obtain ⟨Full,fp,upper⟩ := capped_actual_adaptive_high_rank_exclusion δ (ε/3) dp du ep3
  obtain ⟨S1,Sig,s1,sg,significant⟩ :=
    capped_actual_adaptive_significant_rank_exclusion δ (ε/3) Full dp du ep3 fp
  let D := Sig+4201
  have Dp : 0<D := by dsimp [D]; positivity
  let Speed := max S1 (max 60 (2*(D+1)/δ))
  have sp : 1≤Speed := s1.trans (le_max_left _ _)
  refine ⟨Speed,Full,Sig,sp,fp,sg,?_⟩
  have Dt : Tendsto (fun M : ℕ => log (log (M:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have Et := tendsto_log_atTop.comp Dt
  filter_upwards [upper,significant,capped_actual_adaptive_low_total_rank_exclusion δ (ε/3) D dp ep3 Dp.le,
    Et.eventually_ge_atTop (exp 1),Dt.eventually_ge_atTop (1:ℝ)] with M highRows sigRows lowRows dlarge D1
  intro s A z src ne pr good high low B U ell κ T ts data
  let X := cappedActualLoad M z
  let n : ℝ := A.card
  let O := cappedActualExternalAtoms M U
  let S b := cappedActualSignificantAtoms M U b κ z
  let W₁ := T.filter (fun b => Full*ell≤(O b).card)
  let T₁ := T\W₁
  let W₂ := T₁.filter (fun b => Sig*log ell≤(S b).card)
  let T₂ := T₁\W₂
  let r := ⌊D*log ell⌋₊
  let W₃ := T₂.filter (fun b => (O b).card≤r)
  let V := T₂\W₃
  have thresh (L : ℝ) (Ln : 0≤L) (Le : L≤Speed) :
      L^2*(log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ Ln Le 2) (sq_nonneg _)).trans low
  have low1 := thresh 1 zero_le_one sp
  have lowSig := thresh S1 (zero_le_one.trans s1) (le_max_left _ _)
  have lowR := thresh (max 60 (2*(D+1)/δ)) (by positivity) (le_max_right _ _)
  have side (b : ℕ) (bt : b∈T₁) : (O b).card < Full*ell := by
    obtain ⟨m,nm⟩ := mem_sdiff.mp bt
    exact lt_of_not_ge (fun h => nm (mem_filter.mpr ⟨m,h⟩))
  have sideS (b : ℕ) (bt : b∈T₂) : (S b).card < Sig*log ell := by
    obtain ⟨m,nm⟩ := mem_sdiff.mp bt
    exact lt_of_not_ge (fun h => nm (mem_filter.mpr ⟨m,h⟩))
  have W1sub : W₁⊆T := filter_subset _ _
  have T1sub : T₁⊆T := sdiff_subset
  have W2sub : W₂⊆T₁ := filter_subset _ _
  have T2sub : T₂⊆T₁ := sdiff_subset
  have W3sub : W₃⊆T₂ := filter_subset _ _
  have Vsub : V⊆T₂ := sdiff_subset
  have first : (∑ b∈W₁,X b)≤(ε/3)*n := by
    apply highRows s A z src ne pr good high (by simpa only [one_pow,one_mul] using low1) W₁ (W1sub.trans ts)
    intro b hb
    obtain ⟨bt,rank⟩ := mem_filter.mp hb
    obtain ⟨om,_,un,ol⟩ := data b bt
    exact ⟨rank,om,un,ol⟩
  have second : (∑ b∈W₂,X b)≤(ε/3)*n := by
    apply sigRows s A z src ne pr good high lowSig W₂ (W2sub.trans (T1sub.trans ts))
    intro b hb
    obtain ⟨bt,rank⟩ := mem_filter.mp hb
    obtain ⟨_,_,un,ol⟩ := data b (T1sub bt)
    exact ⟨(side b bt).le,un,ol,rank⟩
  let A0 := log (log (M:ℝ))
  have A0p : 0<A0 := zero_lt_one.trans_le D1
  have ellBig : exp 1≤ell := dlarge.trans (log_le_log A0p (le_max_right _ _))
  have ellp : 0<ell := (exp_pos _).trans_le ellBig
  have log1 : 1≤log ell := (le_log_iff_exp_le ellp).mpr ellBig
  have r1 : 1≤r := Nat.le_floor (by
    simp only [Nat.cast_one]
    have w := mul_le_mul_of_nonneg_left log1 Dp.le
    change 1≤(Sig+4201)*log ell
    dsimp [D] at w
    linarith only [w,sg])
  have rp : 0<r := by omega
  have rb : (r:ℝ)≤D*log ell := Nat.floor_le (mul_nonneg Dp.le (zero_le_one.trans log1))
  have third : (∑ b∈W₃,X b)≤(ε/3)*n := by
    apply lowRows s A z src ne pr good high lowR r W₃ (W3sub.trans (T2sub.trans (T1sub.trans ts))) rp rb
    intro b hb
    obtain ⟨bt,rank⟩ := mem_filter.mp hb
    obtain ⟨_,nr,un,ol⟩ := data b (T1sub (T2sub bt))
    exact ⟨nr,rank,un,ol⟩
  have sum₁ := sum_sdiff (f:=X) W1sub
  have sum₂ := sum_sdiff (f:=X) W2sub
  have sum₃ := sum_sdiff (f:=X) W3sub
  have VT : V⊆T := Vsub.trans (T2sub.trans T1sub)
  have sumV := sum_sdiff (f:=X) VT
  change T₁.sum X+W₁.sum X=T.sum X at sum₁
  change T₂.sum X+W₂.sum X=T₁.sum X at sum₂
  change V.sum X+W₃.sum X=T₂.sum X at sum₃
  refine ⟨V,VT,by linarith only [sum₁,sum₂,sum₃,sumV,first,second,third],?_⟩
  intro b vb
  obtain ⟨bt,notLow⟩ := mem_sdiff.mp vb
  have rlt : r<(O b).card := lt_of_not_ge (fun h => notLow (mem_filter.mpr ⟨bt,h⟩))
  have realRank : D*log ell<((O b).card:ℝ) := Nat.lt_of_floor_lt rlt
  have sr := sideS b bt
  have sub : S b⊆O b := filter_subset _ _
  have dif := card_sdiff sub
  have card : 4200≤(O b\S b).card := by
    have le : (S b).card≤(O b).card := card_le_card sub
    have c := mul_le_mul_of_nonneg_left log1 (by norm_num : (0:ℝ)≤4201)
    rw [mul_one] at c
    have bound : (4200:ℝ)≤(O b).card-(S b).card := by dsimp [D] at realRank; nlinarith only [c,realRank,sr]
    have h : (4200:ℝ)≤((O b\S b).card:ℝ) := by simpa only [dif,Nat.cast_sub le] using bound
    exact_mod_cast h
  have atom (u : ℕ×ℕ) (hu : u∈O b\S b) : U≤cappedActualAtomValue u := by
    obtain ⟨ex,gt⟩ := mem_filter.mp (mem_sdiff.mp hu).1
    have pp := (mem_cappedActualAtoms M b u).mp ex
    exact gt.le.trans (by
      change u.1≤u.1^u.2
      have z := (mem_filter.mp pp.1).2
      simpa only [pow_one] using pow_le_pow_right₀ (show 1≤u.1 from z.pos) pp.2.1)
  have prod : U^4200≤(O b\S b).prod cappedActualAtomValue := calc
    _ ≤ U^(O b\S b).card := by
      by_cases up : 1≤U
      · exact pow_le_pow_right₀ up card
      · have : U=0 := by omega
        simp [this]
    _ = ∏ _u ∈ O b\S b, U := by simp
    _ ≤ _ := prod_le_prod' atom
  exact ⟨(side b (T2sub bt)).le,sr.le,prod⟩

end
end Erdos708
