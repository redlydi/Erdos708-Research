import Erdos708.SlowActualSource
import Erdos708.SlowRankAssembly

namespace Erdos708
open Finset Filter
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§3 last retained-source paragraph and §5. These are the actual external
factors, with the same real prime cutoff encoded by its natural floor.
-/

/-- §3: the actual squarefree external cofactor has the stated full rank
bound and gives the exact capped source load. -/
theorem slow_actual_retained_external_data (M a : ℕ) (x : ℝ) (z : ℕ → ℝ)
    (mp : 1 < M) (aw : a ∈ window 0 M)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) :
    let B := Real.exp x
    let U := ⌊Real.exp (Real.log (M:ℝ)/B^3)⌋₊
    let h := slowActualProfile U a
    let Q := (primesTo M).filter (fun p => U < p)
    let W := Q.filter (· ∣ a/h)
    U ≤ M → (∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a) →
    W.prod id = a/h ∧ (W.card:ℝ) ≤ B^3 ∧
      slowActualLoad M z a = slowActualLoad U z h+W.sum z := by
  classical
  intro B U h Q W um sf
  have ap : 0 < a := (mem_Ioc.mp aw).1
  have am : a ≤ M := by simpa only [zero_add] using (mem_Ioc.mp aw).2
  have prof := slowActualProfile_spec U a ap
  have factor : W.prod id = a/h :=
    slow_retained_external_factorization M U a h aw prof.1 prof.2.1 prof.2.2.2 sf
  have pr (p : ℕ) (pw : p ∈ W) : p.Prime :=
    (mem_filter.mp (mem_filter.mp (mem_filter.mp pw).1).1).2
  have bound : (∏ p ∈ W, (p:ℝ)) ≤ (M:ℝ) := by
    have est : W.prod id ≤ M := by
      rw [factor]
      exact (Nat.div_le_self _ _).trans am
    simpa only [Nat.cast_prod,id_eq] using (Nat.cast_le (α:=ℝ)).mpr est
  have pos (p : ℕ) (pw : p ∈ W) : (0:ℝ) < p := by exact_mod_cast (pr p pw).pos
  have logs := Real.log_le_log (prod_pos pos) bound
  rw [Real.log_prod W (fun p : ℕ => (p:ℝ)) (fun p pw => (pos p pw).ne')] at logs
  have low (p : ℕ) (pw : p ∈ W) : Real.log (M:ℝ)/B^3 ≤ Real.log (p:ℝ) := by
    have rough : U < p := (mem_filter.mp (mem_filter.mp pw).1).2
    have large := (Nat.floor_lt (Real.exp_pos _).le).mp rough
    have lp := Real.log_lt_log (Real.exp_pos _) large
    rw [Real.log_exp] at lp
    exact lp.le
  have count : (W.card:ℝ)*(Real.log (M:ℝ)/B^3) ≤ Real.log (M:ℝ) := by
    calc
      _ = ∑ _p ∈ W, Real.log (M:ℝ)/B^3 := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ p ∈ W, Real.log (p:ℝ) := sum_le_sum low
      _ ≤ _ := logs
  have Lp : 0 < Real.log (M:ℝ) := Real.log_pos (by exact_mod_cast mp)
  have Bp : 0 < B := Real.exp_pos _
  have rank : (W.card:ℝ) ≤ B^3 := by
    have scaled := (le_div_iff₀ (pow_pos Bp 3)).mp
      (show (W.card:ℝ)*Real.log (M:ℝ)/B^3 ≤ Real.log (M:ℝ) by
        simpa only [mul_div_assoc] using count)
    exact (mul_le_mul_right Lp).mp (by simpa only [mul_comm] using scaled)
  exact ⟨factor,rank,(slow_actual_profile_load M U a Q z um ap price
    (Subset.refl Q)).2 sf⟩

/-- §5 (7): the actual rank-strip bound uses the full actual unsaturated
penalty, without imposing a rank bound on target rows. -/
theorem slow_actual_capped_rank_strip (δ C₀ : ℝ)
    (dp : 0 < δ) (du : δ ≤ 1) (cn : 0 ≤ C₀) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ (X θ : ℝ) (s M U m : ℕ) (P T : Finset ℕ) (z : ℕ → ℝ),
      0 < X → 1 ≤ Real.log X → 0 < θ →
      reciprocalMass P ≤ C₀*Real.log X → C*Real.log X ≤ m →
      2 ≤ U → U ≤ M → 20 ≤ Real.log (U:ℝ) →
      P ⊆ (primesTo M).filter (fun p => U < p) →
      (∀ q, 0 ≤ z q) → (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      T ⊆ window 0 M →
      (∀ a ∈ T,
        let h := slowActualProfile U a
        let W := P.filter (· ∣ a/h)
        slowActualLoad U z h < 1 ∧ m ≤ W.card ∧ W.card < 2*m ∧
        2+δ < slowActualLoad U z h+W.sum z ∧
        (θ*W.card ≤ δ/64 ∨ ∀ q ∈ W, θ ≤ z q)) →
      (δ/4/(1+δ/4))*(X^12/K)*θ*(T.card:ℝ) ≤
        ∑ b ∈ (window s M).filter
          (fun b => slowActualLoad U z (slowActualProfile U b) < 1),
            max (slowActualLoad M z b-1) 0 := by
  obtain ⟨C,K,cp,kp,strip⟩ := slow_actual_rank_strip_count δ C₀ dp du cn
  refine ⟨C,K,cp,kp,?_⟩
  intro X θ s M U m P T z xp xl tp mass cm hu um ul ps zn price src over
  have coreN (h : ℕ) : 0 ≤ slowActualLoad U z h := by
    change 0 ≤ ∑ q ∈ primesTo U, min (z q*(h.factorization q:ℝ)) 1
    exact sum_nonneg fun q _ => le_min
      (mul_nonneg (zn q) (Nat.cast_nonneg _)) zero_le_one
  have count := strip X θ s M U m P T z (slowActualLoad U z)
    (slowActualProfile U) xp xl tp mass cm hu ul
    (by intro q pq; have h := mem_filter.mp (ps pq)
        exact ⟨(mem_filter.mp h.1).2,h.2⟩)
    zn coreN (fun a ap => slowActualProfile_spec U a ap) src over
  apply count.trans
  apply sum_le_sum
  intro b bm
  have val := (slow_actual_profile_load M U b P z um
    ((Nat.zero_le s).trans_lt (mem_Ioc.mp (mem_filter.mp bm).1).1) price ps).1
  exact max_le_max (sub_le_sub_right val 1) le_rfl

/-- §5: sum the actual dyadic rank strips at their full capped source
price. The number of strips is logarithmic in the source rank bound. -/
theorem slow_actual_dyadic_rank_price (δ C₀ : ℝ)
    (dp : 0 < δ) (du : δ ≤ 1) (cn : 0 ≤ C₀) :
    ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
      ∀ (X θ W : ℝ) (s M U R : ℕ) (P T : Finset ℕ) (z : ℕ → ℝ),
      0 < X → 1 ≤ Real.log X → 0 < θ → 0 ≤ W →
      reciprocalMass P ≤ C₀*Real.log X →
      2 ≤ U → U ≤ M → 20 ≤ Real.log (U:ℝ) →
      P ⊆ (primesTo M).filter (fun p => U < p) →
      (∀ q, 0 ≤ z q) → (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      T ⊆ window 0 M →
      (∀ a ∈ T,
        let h := slowActualProfile U a
        let S := P.filter (· ∣ a/h)
        slowActualLoad U z h < 1 ∧ 2*C*Real.log X ≤ S.card ∧ S.card ≤ R ∧
        2+δ < slowActualLoad U z h+S.sum z ∧
        (θ*S.card ≤ δ/64 ∨ ∀ q ∈ S, θ ≤ z q) ∧ slowActualLoad M z a ≤ W) →
      (δ/4/(1+δ/4))*(X^12/K)*θ*(∑ a ∈ T, slowActualLoad M z a) ≤
        W*(∑ b ∈ (window s M).filter
          (fun b => slowActualLoad U z (slowActualProfile U b) < 1),
            max (slowActualLoad M z b-1) 0)*((Nat.log 2 R:ℝ)+1) := by
  classical
  obtain ⟨C,K,cp,kp,strip⟩ := slow_actual_capped_rank_strip δ C₀ dp du cn
  refine ⟨C,K,cp,kp,?_⟩
  intro X θ W s M U R P T z xp xl tp wn mass hu um ul ps zn price src over
  let rank := fun a => (P.filter (· ∣ a/slowActualProfile U a)).card
  let J := (range (Nat.log 2 R+1)).filter (fun i => C*Real.log X ≤ ((2^i:ℕ):ℝ))
  let rows := fun i => T.filter (fun a => 2^i ≤ rank a ∧ rank a < 2*2^i)
  let penalty := ∑ b ∈ (window s M).filter
    (fun b => slowActualLoad U z (slowActualProfile U b) < 1),
      max (slowActualLoad M z b-1) 0
  let α := (δ/4/(1+δ/4))*(X^12/K)*θ
  have an : 0 ≤ α := by dsimp [α]; positivity
  have pn : 0 ≤ penalty := sum_nonneg fun _ _ => le_max_right _ _
  have cover : T ⊆ J.biUnion rows := by
    intro a at'
    have data := over a at'
    have positive : 0 < rank a := by
      have lower : 0 < 2*C*Real.log X := by positivity
      have bound : 2*C*Real.log X ≤ (rank a:ℝ) := data.2.1
      exact_mod_cast lower.trans_le bound
    let i := Nat.log 2 (rank a)
    have lo : 2^i ≤ rank a := Nat.pow_log_le_self 2 positive.ne'
    have hi : rank a < 2*2^i := by
      have bound := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (rank a)
      simpa only [pow_succ,mul_comm] using bound
    have index : i ∈ J := by
      apply mem_filter.mpr
      refine ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right data.2.2.1)),?_⟩
      have upper : (rank a:ℝ) < 2*((2^i:ℕ):ℝ) := by exact_mod_cast hi
      linarith only [data.2.1,upper]
    exact mem_biUnion.mpr ⟨i,index,mem_filter.mpr ⟨at',lo,hi⟩⟩
  have counts (i : ℕ) (ij : i ∈ J) : α*((rows i).card:ℝ) ≤ penalty := by
    apply strip X θ s M U (2^i) P (rows i) z xp xl tp mass
      (mem_filter.mp ij).2 hu um ul ps zn price ((filter_subset _ _).trans src)
    intro a am
    obtain ⟨at',lo,hi⟩ := mem_filter.mp am
    have data := over a at'
    exact ⟨data.1,lo,hi,data.2.2.2.1,data.2.2.2.2.1⟩
  have total := sum_le_sum counts
  rw [← mul_sum,sum_const,nsmul_eq_mul] at total
  have card : (T.card:ℝ) ≤ ∑ i ∈ J, ((rows i).card:ℝ) := by
    exact_mod_cast (card_le_card cover).trans
      (Finset.card_biUnion_le (s:=J) (t:=rows))
  have jc : (J.card:ℝ) ≤ (Nat.log 2 R:ℝ)+1 := by
    have bound := card_le_card (show J ⊆ range (Nat.log 2 R+1) from filter_subset _ _)
    simpa only [card_range,Nat.cast_add,Nat.cast_one] using (Nat.cast_le (α:=ℝ)).mpr bound
  have count : α*(T.card:ℝ) ≤ penalty*((Nat.log 2 R:ℝ)+1) :=
    (mul_le_mul_of_nonneg_left card an).trans (total.trans
      (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left jc pn))
  have cost : (∑ a ∈ T, slowActualLoad M z a) ≤ W*(T.card:ℝ) := by
    calc
      _ ≤ ∑ _a ∈ T, W := sum_le_sum fun a at' => (over a at').2.2.2.2.2
      _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]
  calc
    α*(∑ a ∈ T, slowActualLoad M z a) ≤ α*(W*(T.card:ℝ)) :=
      mul_le_mul_of_nonneg_left cost an
    _ = W*(α*(T.card:ℝ)) := by ring
    _ ≤ W*(penalty*((Nat.log 2 R:ℝ)+1)) := mul_le_mul_of_nonneg_left count wn
    _ = _ := by ring

end
end Erdos708
