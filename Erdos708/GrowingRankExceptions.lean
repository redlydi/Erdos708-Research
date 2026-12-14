import Erdos708.GrowingRankCover
import Erdos708.ExceptionalRankCover

namespace Erdos708
open Finset Filter Real
open scoped Topology
noncomputable section

-- Positive-window portion of the already written proof of Theorem 1,
-- needed because the exception repair keeps the same chosen window.
private theorem growing_rank_positive :
    ∀ᶠ M : ℕ in atTop, ∀ (k : ℕ), (k:ℝ)≤(12/25:ℝ)*log (log (M:ℝ)) →
      ∀ (A : Finset ℕ), A.Nonempty →
      (∀ a∈A,2≤a ∧ a≤M ∧ a.primeFactorsList.length≤k) →
      ∀ s : ℕ, tau A (window s M)≤2*A.card-1 := by
  let z : ℝ := 9/25
  let c : ℝ := 12/25
  have zp : 0<z := by norm_num [z]
  have zl : z<1 := by norm_num [z]
  have crit : c*log (1+1/z)<1-z := growing_rank_constant_certificate
  classical
  filter_upwards [eventually_ge_atTop (64:ℕ),growing_rank_gcd_row_budget z c zp zl crit] with M hm row
  intro k hk A ne bounds
  obtain ⟨a₀,ha₀⟩ := ne
  have existsSplit (a : ℕ) :
      ∃ u v : ℕ, a∈A → a=u*v ∧
        ∀ h∈[u,v],∀ p,p.Prime→p∣h→h^2≤a*p := by
    by_cases ha : a∈A
    · obtain ⟨u,v,_,_,e,g⟩ := prime_factor_split a (bounds a ha).1
      exact ⟨u,v,fun _=>⟨e,g⟩⟩
    · exact ⟨1,1,fun h=>False.elim (ha h)⟩
  choose u v huv using existsSplit
  have split : ∀ a∈A,a=u a*v a := fun a ha=>(huv a ha).1
  have greedy : ∀ a∈A,∀ h∈[u a,v a],∀ p,p.Prime→p∣h→h^2≤a*p :=
    fun a ha=>(huv a ha).2
  intro s
  exact
    tau_le_gcd_budget_split A s M a₀ u v ha₀ hm
      (fun a ha=>⟨(bounds a ha).1,(bounds a ha).2.1⟩) split greedy
      (row k hk A a₀ u v bounds split greedy)

/-- Theorem 2 of growing-prime-factors, exact signed interval bound.
The finite condition 2Dm≤n is the eventual budget supplied by 2Dm=o(n). -/
theorem signedTau_le_growing_rank_exceptions :
    ∀ᶠ M : ℕ in atTop, ∀ (A G : Finset ℕ) (x : ℤ),
      G⊆A → G.Nonempty →
      (∀ a∈A,2≤a ∧ a≤M) →
      (∀ a∈G,(a.primeFactorsList.length:ℝ)≤(12/25:ℝ)*log (log (M:ℝ))) →
      3*A.card<M →
      2*exceptionalRankD M (3*A.card)*(A\G).card≤A.card →
      signedTau A (signedWindow x M)≤
        2*G.card-1+(2*exceptionalRankD M (3*A.card)-1)*(A\G).card := by
  classical
  filter_upwards [growing_rank_positive] with M positive
  intro A G x sub gne bounds rank large small
  let D := exceptionalRankD M (3*A.card)
  let k := Nat.floor ((12/25:ℝ)*log (log (M:ℝ)))
  have gne' := gne
  obtain ⟨a,ha⟩ := gne'
  have nn : 0≤(12/25:ℝ)*log (log (M:ℝ)) :=
    (Nat.cast_nonneg a.primeFactorsList.length).trans (rank a ha)
  have kr : (k:ℝ)≤(12/25:ℝ)*log (log (M:ℝ)) := Nat.floor_le nn
  have gr : ∀ a∈G,2≤a ∧ a≤M ∧ a.primeFactorsList.length≤k := by
    intro b hb
    refine ⟨(bounds b (sub hb)).1,(bounds b (sub hb)).2,?_⟩
    by_cases h : b.primeFactorsList.length=0
    · simp [h]
    · exact (Nat.le_floor_iff' h).mpr (rank b hb)
  have gc := card_pos.mpr gne
  have le := card_le_card sub
  have room : 2*G.card-1+(2*D-1)*(A\G).card≤3*A.card := by
    have h := Nat.mul_le_mul_right (A\G).card (Nat.sub_le (2*D) 1)
    change 2*D*(A\G).card≤A.card at small
    omega
  exact signedTau_le_of_positive_windows A M
    (fun a ha=>⟨by have := (bounds a ha).1; omega,(bounds a ha).2⟩)
    (2*G.card-1+(2*D-1)*(A\G).card) (by omega)
    (fun s=>tau_le_exceptional_rank_ceiling A G M s sub gne
      (fun a ha=>⟨by have := (bounds a ha).1; omega,(bounds a ha).2⟩)
      (positive k kr G gne gr s) large room) x

/-- The asymptotic statement of Theorem 2, with the source size
tending to infinity and the original exceptional-block ratio tending to zero. -/
theorem growing_rank_exceptions_asymptotic
    (A G : ℕ→Finset ℕ) (M : ℕ→ℕ) (x : ℕ→ℤ)
    (nlarge : Tendsto (fun t=>(A t).card) atTop atTop)
    (sub : ∀ t,G t⊆A t) (gne : ∀ t,(G t).Nonempty)
    (bounds : ∀ t,∀ a∈A t,2≤a ∧ a≤M t)
    (rank : ∀ t,∀ a∈G t,(a.primeFactorsList.length:ℝ)≤
      (12/25:ℝ)*log (log (M t:ℝ)))
    (large : ∀ t,3*(A t).card<M t)
    (rare : Tendsto (fun t=>((2*exceptionalRankD (M t) (3*(A t).card)*
      (A t\G t).card:ℕ):ℝ)/(A t).card) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ t : ℕ in atTop,
      signedTau (A t) (signedWindow (x t) (M t))≤
        2*(G t).card-1+(2*exceptionalRankD (M t) (3*(A t).card)-1)*(A t\G t).card ∧
      (signedTau (A t) (signedWindow (x t) (M t)):ℝ)≤(2+ε)*(A t).card := by
  intro ε ep
  obtain ⟨N,hN⟩ := eventually_atTop.1 signedTau_le_growing_rank_exceptions
  have small : ∀ᶠ t : ℕ in atTop,
      ((2*exceptionalRankD (M t) (3*(A t).card)*(A t\G t).card:ℕ):ℝ)/(A t).card<min 1 ε :=
    rare.eventually (gt_mem_nhds (lt_min (by norm_num) ep))
  filter_upwards [(tendsto_atTop.1 nlarge) N,small] with t ht hs
  let D := exceptionalRankD (M t) (3*(A t).card)
  let m := (A t\G t).card
  have gc := card_pos.mpr (gne t)
  have le := card_le_card (sub t)
  have np : 0<((A t).card:ℝ) := by exact_mod_cast (show 0<(A t).card by omega)
  change ((2*D*m:ℕ):ℝ)/(A t).card<min 1 ε at hs
  have budgetReal := (div_lt_iff₀ np).mp (hs.trans_le (min_le_left 1 ε))
  have budget : 2*D*m≤(A t).card := by
    exact_mod_cast (show ((2*D*m:ℕ):ℝ)≤(A t).card by simpa using budgetReal.le)
  have εbound := (div_lt_iff₀ np).mp (hs.trans_le (min_le_right 1 ε))
  have final := hN (M t) (by have := large t; omega) (A t) (G t) (x t)
    (sub t) (gne t) (bounds t) (rank t) (large t) budget
  refine ⟨final,?_⟩
  have upper : signedTau (A t) (signedWindow (x t) (M t))≤
      2*(A t).card+2*D*m := by
    have h := Nat.mul_le_mul_right m (Nat.sub_le (2*D) 1)
    change signedTau (A t) (signedWindow (x t) (M t))≤
      2*(G t).card-1+(2*D-1)*m at final
    omega
  have ur : (signedTau (A t) (signedWindow (x t) (M t)):ℝ)≤
      2*((A t).card:ℝ)+((2*D*m:ℕ):ℝ) := by exact_mod_cast upper
  linarith only [ur,εbound]

/-- The polynomial range in Theorem 2 bounds its logarithmic ceiling
uniformly in the maximum modulus. -/
theorem exceptional_rank_ceiling_polynomial (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ M : ℕ, (n:ℝ)^(1+ε)≤M →
      exceptionalRankD M (3*n)≤Nat.ceil (2*(1+ε)/ε) := by
  have ltTop : Tendsto (fun n : ℕ=>log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),(tendsto_atTop.1 ltTop) (2*log 3/ε)] with n hn hlog
  intro M hM
  have nr : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have mr : 0<(M:ℝ) := (Real.rpow_pos_of_pos nr _).trans_le hM
  have ln : 0<log (n:ℝ) := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have lm := Real.log_le_log (Real.rpow_pos_of_pos nr (1+ε)) hM
  rw [Real.log_rpow nr] at lm
  have small := (div_le_iff₀ ep).mp hlog
  have l3n : log ((3*n:ℕ):ℝ)=log 3+log (n:ℝ) := by
    push_cast
    exact Real.log_mul (by norm_num) nr.ne'
  have divlog : log ((M:ℝ)/((3*n:ℕ):ℝ))=log (M:ℝ)-log 3-log (n:ℝ) := by
    rw [Real.log_div mr.ne' (by positivity : ((3*n:ℕ):ℝ)≠0),l3n]
    ring
  have lc : log 3+log (n:ℝ)≤(1+ε/2)*log (n:ℝ) := by nlinarith only [small]
  have factor : (1+ε/2)*log (n:ℝ)≤(1+ε/2)*(log (M:ℝ)/(1+ε)) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ (by linarith : 0<1+ε)).mpr (by nlinarith only [lm])) (by linarith)
  have lower : ε/(2*(1+ε))*log (M:ℝ)≤log ((M:ℝ)/((3*n:ℕ):ℝ)) := by
    rw [divlog]
    have id : log (M:ℝ)-(1+ε/2)*(log (M:ℝ)/(1+ε))=
        ε/(2*(1+ε))*log (M:ℝ) := by field_simp <;> ring
    rw [←id]
    linarith only [lc,factor]
  have ml : 0<log (M:ℝ) := by nlinarith only [ln,lm,mul_pos ep ln]
  have dl : 0<log ((M:ℝ)/((3*n:ℕ):ℝ)) :=
    (mul_pos (div_pos ep (by positivity)) ml).trans_le lower
  unfold exceptionalRankD
  apply Nat.ceil_le_ceil
  apply (div_le_iff₀ dl).mpr
  have h := mul_le_mul_of_nonneg_left lower (show 0≤2*(1+ε)/ε by positivity)
  have id : 2*(1+ε)/ε*(ε/(2*(1+ε))*log (M:ℝ))=log (M:ℝ) := by field_simp <;> ring
  rwa [id] at h


/-- The final polynomial-range consequence of Theorem 2. -/
theorem growing_rank_exceptions_polynomial
    (A G : ℕ→Finset ℕ) (M : ℕ→ℕ) (x : ℕ→ℤ)
    (nlarge : Tendsto (fun t=>(A t).card) atTop atTop)
    (sub : ∀ t,G t⊆A t) (gne : ∀ t,(G t).Nonempty)
    (bounds : ∀ t,∀ a∈A t,2≤a ∧ a≤M t)
    (rank : ∀ t,∀ a∈G t,(a.primeFactorsList.length:ℝ)≤
      (12/25:ℝ)*log (log (M t:ℝ)))
    (large : ∀ t,3*(A t).card<M t)
    (δ : ℝ) (dp : 0<δ)
    (polynomial : ∀ᶠ t : ℕ in atTop, ((A t).card:ℝ)^(1+δ)≤M t)
    (rare : Tendsto (fun t=>((A t\G t).card:ℝ)/(A t).card) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0<ε → ∀ᶠ t : ℕ in atTop,
      signedTau (A t) (signedWindow (x t) (M t))≤
        2*(G t).card-1+(2*exceptionalRankD (M t) (3*(A t).card)-1)*(A t\G t).card ∧
      (signedTau (A t) (signedWindow (x t) (M t)):ℝ)≤(2+ε)*(A t).card := by
  let C := Nat.ceil (2*(1+δ)/δ)
  have bounded : ∀ᶠ t : ℕ in atTop, exceptionalRankD (M t) (3*(A t).card)≤C := by
    have h := nlarge.eventually (exceptional_rank_ceiling_polynomial δ dp)
    filter_upwards [h,polynomial] with t ht hp
    exact ht (M t) hp
  have vanish : Tendsto (fun t=>((2*exceptionalRankD (M t) (3*(A t).card)*
      (A t\G t).card:ℕ):ℝ)/(A t).card) atTop (𝓝 0) := by
    have upper : Tendsto (fun t : ℕ=>(2*(C:ℝ))*(((A t\G t).card:ℝ)/(A t).card))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using rare.const_mul (2*(C:ℝ))
    apply squeeze_zero' (Eventually.of_forall (fun _=>by positivity)) _ upper
    filter_upwards [bounded] with t ht
    push_cast
    rw [mul_div_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) (by norm_num)
  exact growing_rank_exceptions_asymptotic A G M x nlarge sub gne bounds rank large vanish

end
end Erdos708
