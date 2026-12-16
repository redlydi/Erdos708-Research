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
    exact_mod_cast est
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

end
end Erdos708
