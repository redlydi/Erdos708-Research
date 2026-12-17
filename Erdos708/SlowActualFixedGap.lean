import Erdos708.SlowActualDiffuse
import Erdos708.CoverageCompletion

namespace Erdos708
open Finset Real Filter
open scoped Classical
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§9 (11)–(12), with the §2 mean and canonical exponential moment.
Use the actual diffuse estimate, remove its constant, and recap each
remaining heavy base. The new capped witness retains gap ε/2; this
does not assert that its uncapped counterpart retains the gap.

Candidates pending GitHub CI compilation and foundational review.
-/

def slowFixedGapHeavy (M : ℕ) (β : ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
  cappedLoad ((primesTo M).filter (fun p => β < z p))
    (fun p j => min (z p*(j:ℝ)) 1)

def slowFixedGapPrices (β C : ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
  fun p => if z p ≤ β then 0 else min (z p/(1-C)) 1

def slowFixedGapActive (M : ℕ) (z : ℕ → ℝ) : Finset ℕ :=
  (primesTo M).filter (fun p => 0 < z p)

/-- Only positive-price bases are counted; other prime factors are unrestricted. -/
def slowFixedGapRank (M : ℕ) (z : ℕ → ℝ) (b : ℕ) : ℕ :=
  ((slowFixedGapActive M z).filter (fun p => p ∣ b)).card

private theorem fg_hinge_lipschitz (x y : ℝ) :
    |max (x-1) 0-max (y-1) 0| ≤ |x-y| := by
  simp only [max_def]
  split_ifs <;> exact abs_le.mpr ⟨by linarith [neg_abs_le (x-y),le_abs_self (x-y)],
    by linarith [neg_abs_le (x-y),le_abs_self (x-y)]⟩

private theorem fg_light_objective_error (A : Finset ℕ) (s M : ℕ)
    (β C : ℝ) (z : ℕ → ℝ) (src : A ⊆ window 0 M) :
    objective A (window s M) (slowActualLoad M z)-
      objective A (window s M) (fun b => C+slowFixedGapHeavy M β z b) ≤
        (∑ b ∈ window 0 M, |slowDiffuseLight M β z b-C|)+
          (∑ b ∈ window s M, |slowDiffuseLight M β z b-C|) := by
  let Q := slowDiffuseLight M β z
  let H := slowFixedGapHeavy M β z
  let Z := slowActualLoad M z
  have split (b : ℕ) : Z b = Q b+H b := by
    have h := sum_filter_add_sum_filter_not (primesTo M)
      (fun p => z p ≤ β) (fun p => min (z p*(b.factorization p:ℝ)) 1)
    simpa only [Z,Q,H,slowActualLoad,slowDiffuseLight,slowFixedGapHeavy,cappedLoad,
      not_le] using h.symm
  have source := sum_le_sum fun a (_ : a ∈ A) => le_abs_self (Q a-C)
  have each (b : ℕ) :
      max (C+H b-1) 0-max (Z b-1) 0 ≤ |Q b-C| := by
    have h := (le_abs_self (max (C+H b-1) 0-max (Z b-1) 0)).trans
      (fg_hinge_lipschitz (C+H b) (Z b))
    have eq : C+H b-Z b = -(Q b-C) := by rw [split]; ring
    simpa only [eq,abs_neg] using h
  have tgt := sum_le_sum fun b (_ : b ∈ window s M) => each b
  have sub := sum_le_sum_of_subset_of_nonneg src
    (fun b _ _ => abs_nonneg (Q b-C))
  have identity : objective A (window s M) Z-
      objective A (window s M) (fun b => C+H b) =
        (∑ a ∈ A, (Q a-C))+
          (∑ b ∈ window s M, (max (C+H b-1) 0-max (Z b-1) 0)) := by
    unfold objective
    simp_rw [split]
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul]
    ring
  rw [identity]
  exact add_le_add (source.trans sub) tgt

private theorem fg_heavy_domination (A : Finset ℕ) (s M : ℕ)
    (β : ℝ) (z : ℕ → ℝ) (src : A ⊆ window 0 M)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) :
    (∀ b ∈ window s M, 0 ≤ slowFixedGapHeavy M β z b) ∧
      (∑ a ∈ A, slowFixedGapHeavy M β z a) ≤
        ∑ b ∈ window s M, slowFixedGapHeavy M β z b := by
  have bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M := by
    intro a ha
    simpa [window] using src ha
  have per (p : ℕ) (hp : p ∈ (primesTo M).filter (fun p => β < z p)) :
      (∑ a ∈ A, min (z p*(a.factorization p:ℝ)) 1) ≤
        ∑ b ∈ window s M, min (z p*(b.factorization p:ℝ)) 1 := by
    have mem := (mem_filter.mp hp).1
    have zn := (price p mem).1
    have mono : Monotone (fun j : ℕ => min (z p*(j:ℝ)) 1) := by
      intro j k h
      exact min_le_min_right 1 (mul_le_mul_of_nonneg_left (by exact_mod_cast h) zn)
    have h := monotone_valuation_transfer (mem_filter.mp mem).2 bounds
      (fun b hb => (Nat.zero_le s).trans_lt (mem_Ioc.mp hb).1)
      (whole_window_covers s bounds) (fun j => min (z p*(j:ℝ)) 1) mono
    simpa using h
  constructor
  · intro b _
    exact sum_nonneg fun p hp => le_min
      (mul_nonneg (price p (mem_filter.mp hp).1).1 (Nat.cast_nonneg _)) zero_le_one
  · simp only [slowFixedGapHeavy,cappedLoad]
    rw [sum_comm (s := A),sum_comm (s := window s M)]
    exact sum_le_sum per

private theorem fg_recapped_base (z d : ℝ) (j : ℕ)
    (zn : 0 ≤ z) (dp : 0 < d) (du : d ≤ 1) :
    min (min (z*(j:ℝ)) 1/d) 1 = min (min (z/d) 1*(j:ℝ)) 1 := by
  by_cases jz : j = 0
  · subst j
    simp
  have j1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have jn : (0:ℝ) ≤ j := Nat.cast_nonneg _
  have dz : (1:ℝ) ≤ 1/d := (le_div_iff₀ dp).mpr (by linarith)
  by_cases h : z*(j:ℝ) ≤ 1
  · rw [min_eq_left h]
    by_cases a : z/d ≤ 1
    · rw [min_eq_left a]
      congr 1
      ring
    · have high : 1 ≤ z/d*(j:ℝ) := by nlinarith [le_of_not_ge a]
      rw [min_eq_right (le_of_not_ge a),one_mul,min_eq_right j1]
      have high' : 1 ≤ z*(j:ℝ)/d := by convert high using 1 <;> ring
      exact min_eq_right high'
  · rw [min_eq_right (le_of_not_ge h),min_eq_right dz]
    have high : 1 ≤ z*(j:ℝ)/d := by
      apply (le_div_iff₀ dp).mpr
      linarith only [du,le_of_not_ge h]
    by_cases a : z/d ≤ 1
    · rw [min_eq_left a]
      apply Eq.symm
      exact min_eq_right (by convert high using 1 <;> ring)
    · rw [min_eq_right (le_of_not_ge a),one_mul,min_eq_right j1]

private theorem fg_actual_recap (A : Finset ℕ) (s M : ℕ)
    (β C : ℝ) (z : ℕ → ℝ) (src : A ⊆ window 0 M)
    (cn : 0 ≤ C) (cu : C < 1)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) :
    objective A (window s M) (fun b => slowFixedGapHeavy M β z b/(1-C)) ≤
      objective A (window s M) (slowActualLoad M (slowFixedGapPrices β C z)) := by
  let P := (primesTo M).filter (fun p => β < z p)
  let d := 1-C
  let f := fun p (j : ℕ) => min (z p*(j:ℝ)) 1/d
  let X := fun (b : ℕ) => ∑ p ∈ P, f p (b.factorization p)
  let Y := fun (b : ℕ) => ∑ p ∈ P, min (f p (b.factorization p)) 1
  let R := fun p (j : ℕ) => max (f p j-1) 0
  have dp : 0 < d := by dsimp only [d]; linarith
  have du : d ≤ 1 := by dsimp only [d]; linarith
  have bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M := by
    intro a ha
    simpa [window] using src ha
  have fn (p : ℕ) (hp : p ∈ P) (j : ℕ) : 0 ≤ f p j :=
    div_nonneg (le_min (mul_nonneg (price p (mem_filter.mp hp).1).1
      (Nat.cast_nonneg _)) zero_le_one) dp.le
  have fm (p : ℕ) (hp : p ∈ P) : Monotone (f p) := by
    intro j k h
    exact div_le_div_of_nonneg_right (min_le_min_right 1
      (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (price p (mem_filter.mp hp).1).1)) dp.le
  have residual (b : ℕ) : X b-Y b = ∑ p ∈ P, R p (b.factorization p) := by
    simp only [X,Y,← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    dsimp only [R]
    simp only [min_def,max_def]
    split_ifs <;> linarith
  have trans : (∑ a ∈ A, (X a-Y a)) ≤ ∑ b ∈ window s M, (X b-Y b) := by
    simp_rw [residual]
    rw [sum_comm (s := A),sum_comm (s := window s M)]
    apply sum_le_sum
    intro p hp
    have mono : Monotone (R p) := fun j k h => max_le_max_right _
      (sub_le_sub_right (fm p hp h) _)
    have h := monotone_valuation_transfer (mem_filter.mp (mem_filter.mp hp).1).2
      bounds (fun b hb => (Nat.zero_le s).trans_lt (mem_Ioc.mp hb).1)
      (whole_window_covers s bounds) (R p) mono
    have zero : R p 0 = 0 := by simp [R,f]
    simpa only [zero,sub_zero] using h
  have hinge : (∑ b ∈ window s M, (max (X b-1) 0-max (Y b-1) 0)) =
      ∑ b ∈ window s M, (X b-Y b) :=
    sum_congr rfl fun b _ => cap_hinge P (fun p => f p (b.factorization p))
      (fun p hp => fn p hp _)
  have capped : objective A (window s M) X ≤ objective A (window s M) Y := by
    simp only [sum_sub_distrib] at trans hinge
    unfold objective
    linarith only [trans,hinge]
  have ex (b : ℕ) : X b = slowFixedGapHeavy M β z b/(1-C) := by
    simp only [X,f,d,slowFixedGapHeavy,cappedLoad,P,div_eq_mul_inv,sum_mul]
  have ey (b : ℕ) : Y b = slowActualLoad M (slowFixedGapPrices β C z) b := by
    symm
    unfold slowActualLoad cappedLoad slowFixedGapPrices
    have trimmed : (∑ p ∈ primesTo M,
        min ((if z p ≤ β then 0 else min (z p/(1-C)) 1)*(b.factorization p:ℝ)) 1) =
      ∑ p ∈ P, min (min (z p/(1-C)) 1*(b.factorization p:ℝ)) 1 := by
      rw [show P = (primesTo M).filter (fun p => β < z p) from rfl,sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases h : z p ≤ β
      · simp [h,not_lt.mpr h]
      · simp [h,lt_of_not_ge h]
    rw [trimmed]
    apply sum_congr rfl
    intro p hp
    exact (fg_recapped_base (z p) d (b.factorization p)
      (price p (mem_filter.mp hp).1).1 dp du).symm
  simpa only [objective,ex,ey] using capped

/-- §9: once the actual L1 error has been paid, the written constant
removal and monotone-base recap retain the stated half gap. -/
private theorem fg_floor_of_paid_error (A : Finset ℕ) (s M : ℕ)
    (β C ε : ℝ) (z : ℕ → ℝ) (ep : 0 < ε) (bp : 0 < β) (bu : β ≤ 1)
    (src : A ⊆ window 0 M) (half : 2*A.card ≤ M) (ne : A.Nonempty)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) (cn : 0 ≤ C)
    (gap : (2+ε)*(A.card:ℝ) ≤ objective A (window s M) (slowActualLoad M z))
    (error : (∑ b ∈ window 0 M, |slowDiffuseLight M β z b-C|)+
      (∑ b ∈ window s M, |slowDiffuseLight M β z b-C|) ≤ ε/2*(A.card:ℝ)) :
    C < 1 ∧
      (∀ p ∈ primesTo M, slowFixedGapPrices β C z p = 0 ∨
        (β ≤ slowFixedGapPrices β C z p ∧ slowFixedGapPrices β C z p ≤ 1)) ∧
      (2+ε/2)*(A.card:ℝ) ≤
        objective A (window s M) (slowActualLoad M (slowFixedGapPrices β C z)) := by
  let H := slowFixedGapHeavy M β z
  have np : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr ne
  have paid := fg_light_objective_error A s M β C z src
  have shifted : (2+ε/2)*(A.card:ℝ) ≤ objective A (window s M) (fun b => C+H b) := by
    linarith only [paid,error,gap]
  have cu : C < 1 := by
    by_contra h
    have dom := fg_heavy_domination A s M β z src price
    have sz : A.card ≤ (window s M).card := by
      have h := card_le_card src
      simpa [window] using h
    have bound := fixed_gap_saturated_offset A (window s M) H C
      (le_of_not_gt h) sz dom.1 dom.2
    nlinarith only [shifted,bound,np,ep]
  have dp : 0 < 1-C := by linarith only [cu]
  have identity := fixed_gap_constant_offset A (window s M) H C cu
  have normalized : (2+ε/2)*(A.card:ℝ) ≤
      objective A (window s M) (fun b => H b/(1-C)) := by
    have nle : (A.card:ℝ) ≤ (2+ε/2)*(A.card:ℝ) := by nlinarith only [np,ep]
    have constant := mul_le_mul_of_nonneg_left nle cn
    by_contra! h
    have strict := mul_lt_mul_of_pos_left h dp
    rw [identity] at shifted
    nlinarith only [shifted,strict,constant]
  refine ⟨cu,?_,normalized.trans (fg_actual_recap A s M β C z src cn cu price)⟩
  intro p hp
  by_cases light : z p ≤ β
  · exact Or.inl (by simp [slowFixedGapPrices,light])
  · refine Or.inr ⟨?_,?_⟩
    · have zd : z p ≤ z p/(1-C) := by
        apply (le_div_iff₀ dp).mpr
        nlinarith only [cn,(price p hp).1]
      simp only [slowFixedGapPrices,if_neg light]
      exact le_min ((le_of_not_ge light).trans zd) bu
    · simp only [slowFixedGapPrices,if_neg light]
      exact min_le_right _ _

/-- §9 after (12): the first price layers of the new capped witness
bound the reciprocal mass of its active bases by eight divided by β. -/
theorem slow_actual_active_reciprocal_mass (A : Finset ℕ) (s M : ℕ)
    (β : ℝ) (z : ℕ → ℝ) (mp : 0 < M) (bp : 0 < β)
    (src : A ⊆ window 0 M) (half : 2*A.card ≤ M)
    (floor : ∀ p ∈ primesTo M, z p = 0 ∨ (β ≤ z p ∧ z p ≤ 1))
    (good : 0 ≤ objective A (window s M) (slowActualLoad M z)) :
    (∑ p ∈ slowFixedGapActive M z, (1:ℝ)/p) ≤ 8/β := by
  have price (p : ℕ) (hp : p ∈ primesTo M) : 0 ≤ z p ∧ z p ≤ 1 := by
    rcases floor p hp with h | h
    · simp [h]
    · exact ⟨bp.le.trans h.1,h.2⟩
  have mass := slow_actual_capped_reciprocal_price A s M z mp src half price good
  have sub : slowFixedGapActive M z ⊆ primesTo M := filter_subset _ _
  have active (p : ℕ) (hp : p ∈ slowFixedGapActive M z) : β ≤ z p := by
    rcases floor p (sub hp) with h | h
    · have pos := (mem_filter.mp hp).2
      rw [h] at pos
      exact False.elim (lt_irrefl 0 pos)
    · exact h.1
  apply (le_div_iff₀ bp).mpr
  calc
    (∑ p ∈ slowFixedGapActive M z, (1:ℝ)/p)*β =
        ∑ p ∈ slowFixedGapActive M z, β/(p:ℝ) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ ∑ p ∈ slowFixedGapActive M z, z p/(p:ℝ) :=
      sum_le_sum fun p hp => div_le_div_of_nonneg_right (active p hp) (Nat.cast_nonneg _)
    _ ≤ ∑ p ∈ primesTo M, z p/(p:ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub
        (fun p hp _ => div_nonneg (price p hp).1 (Nat.cast_nonneg _))
    _ ≤ 8 := mass

/-- §9 after (12): the canonical exponential moment counts distinct
active priced bases, independently of any small-prime cutoff. -/
theorem slow_actual_priced_rank_exponential (A : Finset ℕ) (s M : ℕ)
    (β : ℝ) (z : ℕ → ℝ) (mp : 0 < M) (bp : 0 < β)
    (src : A ⊆ window 0 M) (half : 2*A.card ≤ M)
    (floor : ∀ p ∈ primesTo M, z p = 0 ∨ (β ≤ z p ∧ z p ≤ 1))
    (good : 0 ≤ objective A (window s M) (slowActualLoad M z)) :
    (∑ b ∈ window 0 M, Real.exp (slowFixedGapRank M z b:ℝ))/(M:ℝ) ≤
      Real.exp (Real.exp 1*(8/β)) := by
  let P := slowFixedGapActive M z
  let w := fun (_ j : ℕ) => if j = 0 then (0:ℝ) else 1
  have primes (p : ℕ) (hp : p ∈ P) : p.Prime :=
    (mem_filter.mp (mem_filter.mp hp).1).2
  have zero (p : ℕ) (_ : p ∈ P) : w p 0 = 0 := by simp [w]
  have mono (p : ℕ) (_ : p ∈ P) : Monotone (w p) := by
    intro j k hjk
    by_cases hk : k = 0
    · have hj : j = 0 := by omega
      simp [w,hj,hk]
    · by_cases hj : j = 0 <;> simp [w,hj,hk]
  have cap (p : ℕ) (_ : p ∈ P) (j : ℕ) : w p j ≤ 1 := by
    dsimp only [w]
    split_ifs <;> norm_num
  have layer (p j : ℕ) : priceLayer (w p) j = if j = 1 then (1:ℝ) else 0 := by
    cases j with
    | zero => simp [priceLayer,w]
    | succ j => cases j <;> simp [priceLayer,w]
  have localMass (p : ℕ) : priceMass w M p = (1:ℝ)/p := by
    unfold priceMass
    simp only [layer]
    have term (j : ℕ) : (if j = 1 then (1:ℝ) else 0)/(p:ℝ)^j =
        if j = 1 then (1:ℝ)/p else 0 := by
      by_cases h : j = 1 <;> simp [h]
    simp_rw [term]
    simp [show 1 < M+1 by omega]
  have rank (b : ℕ) (hb : b ∈ window 0 M) :
      (slowFixedGapRank M z b:ℝ) = cappedLoad P w b := by
    have bn : b ≠ 0 := (mem_Ioc.mp hb).1.ne'
    rw [slowFixedGapRank,card_filter,Nat.cast_sum]
    apply sum_congr rfl
    intro p hp
    by_cases dv : p ∣ b
    · have vp := (primes p hp).factorization_pos_of_dvd bn dv
      simp [w,dv,ne_of_gt vp]
    · have vz := Nat.factorization_eq_zero_of_not_dvd dv
      simp [w,dv,vz]
  have moment := capped_exponential_moment M M P w mp le_rfl primes zero mono cap
  have mass := slow_actual_active_reciprocal_mass A s M β z mp bp src half floor good
  have total : (∑ p ∈ P, priceMass w M p) = ∑ p ∈ P, (1:ℝ)/p :=
    sum_congr rfl fun p _ => localMass p
  rw [total] at moment
  have same : (∑ b ∈ window 0 M, Real.exp (slowFixedGapRank M z b:ℝ)) =
      ∑ b ∈ window 0 M, Real.exp (cappedLoad P w b) :=
    sum_congr rfl fun b hb => congrArg Real.exp (rank b hb)
  rw [same]
  exact moment.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left mass (Real.exp_pos 1).le))

/-- §9 (12), including its active-mass and priced-rank consequences.
The threshold β depends only on the fixed density lower bound and gap.
The conclusion concerns the explicitly constructed new capped vector. -/
theorem slow_eventual_actual_capped_price_floor (ρ₀ ε : ℝ)
    (rp : 0 < ρ₀) (ep : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧
      ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
        A ⊆ window 0 M → ρ₀*(M:ℝ) ≤ A.card → 2*A.card ≤ M →
        (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
        (2+ε)*(A.card:ℝ) ≤ objective A (window s M) (slowActualLoad M z) →
        let C := slowDiffuseMean M.sqrt.sqrt.sqrt β z
        let zh := slowFixedGapPrices β C z
        0 ≤ C ∧ C < 1 ∧
          (∀ p ∈ primesTo M, zh p = 0 ∨ (β ≤ zh p ∧ zh p ≤ 1)) ∧
          (2+ε/2)*(A.card:ℝ) ≤ objective A (window s M) (slowActualLoad M zh) ∧
          (∑ p ∈ slowFixedGapActive M zh, (1:ℝ)/p) ≤ 8/β ∧
          (∑ b ∈ window 0 M, Real.exp (slowFixedGapRank M zh b:ℝ))/(M:ℝ) ≤
            Real.exp (Real.exp 1*(8/β)) := by
  let r := min 1 (ε*ρ₀/512)
  let β := r^2
  have rpos : 0 < r := lt_min zero_lt_one (by positivity)
  have rone : r ≤ 1 := min_le_left _ _
  have rsmall : r ≤ ε*ρ₀/512 := min_le_right _ _
  have bp : 0 < β := sq_pos_of_pos rpos
  have bu : β ≤ 1 := by
    simpa only [β,one_pow] using pow_le_pow_left₀ rpos.le rone 2
  have ηpos : 0 < ε*ρ₀/4 := by positivity
  refine ⟨β,bp,bu,?_⟩
  filter_upwards [slow_eventual_actual_diffuse_light β (ε*ρ₀/4) bp bu ηpos,
    eventually_ge_atTop 1] with M diffuse large
  intro s A z src density half price gap C zh
  have mp : 0 < M := by omega
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  have np : (0:ℝ) < A.card := (mul_pos rp mr).trans_le density
  have ne : A.Nonempty := card_pos.mp (by exact_mod_cast np)
  have good : 0 ≤ objective A (window s M) (slowActualLoad M z) :=
    (mul_nonneg (by linarith : 0 ≤ 2+ε) np.le).trans gap
  have actual := diffuse s A z src half price good
  have root : Real.sqrt β = r := Real.sqrt_sq rpos.le
  have coefficient : 128*Real.sqrt β+ε*ρ₀/4 ≤ ε*ρ₀/2 := by
    rw [root]
    linarith only [rsmall]
  have paid : (∑ b ∈ window 0 M, |slowDiffuseLight M β z b-C|)+
      (∑ b ∈ window s M, |slowDiffuseLight M β z b-C|) ≤ ε/2*(A.card:ℝ) := by
    have a := mul_le_mul_of_nonneg_right coefficient mr.le
    have b := mul_le_mul_of_nonneg_left density (show 0 ≤ ε/2 by positivity)
    linarith only [actual.2,a,b]
  have reduction := fg_floor_of_paid_error A s M β C ε z ep bp bu src half ne
    price actual.1 gap paid
  have newgood : 0 ≤ objective A (window s M) (slowActualLoad M zh) :=
    (mul_nonneg (by linarith : 0 ≤ 2+ε/2) np.le).trans reduction.2.2
  exact ⟨actual.1,reduction.1,reduction.2.1,reduction.2.2,
    slow_actual_active_reciprocal_mass A s M β zh mp bp src half reduction.2.1 newgood,
    slow_actual_priced_rank_exponential A s M β zh mp bp src half reduction.2.1 newgood⟩

/-- §9 (12) for the original uncapped witnesses, using the original
full-base cap before the diffuse replacement. The output gap is capped. -/
theorem slow_eventual_actual_price_floor (ρ₀ ε : ℝ)
    (rp : 0 < ρ₀) (ep : 0 < ε) :
    ∃ β : ℝ, 0 < β ∧ β ≤ 1 ∧
      ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
        A ⊆ window 0 M → ρ₀*(M:ℝ) ≤ A.card → 2*A.card ≤ M →
        (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
        (2+ε)*(A.card:ℝ) ≤ objective A (window s M)
          (fun b => ∑ p ∈ primesTo M, z p*(b.factorization p:ℝ)) →
        ∃ zh : ℕ → ℝ,
          (∀ p ∈ primesTo M, zh p = 0 ∨ (β ≤ zh p ∧ zh p ≤ 1)) ∧
          (2+ε/2)*(A.card:ℝ) ≤ objective A (window s M) (slowActualLoad M zh) ∧
          (∑ p ∈ slowFixedGapActive M zh, (1:ℝ)/p) ≤ 8/β ∧
          (∑ b ∈ window 0 M, Real.exp (slowFixedGapRank M zh b:ℝ))/(M:ℝ) ≤
            Real.exp (Real.exp 1*(8/β)) := by
  obtain ⟨β,bp,bu,eventual⟩ := slow_eventual_actual_capped_price_floor ρ₀ ε rp ep
  refine ⟨β,bp,bu,?_⟩
  filter_upwards [eventual] with M reduction
  intro s A z src density half price gap
  have cap := objective_le_capped A M s (primesTo M) z
    (fun a ha => by
      obtain ⟨lo,hi⟩ := mem_Ioc.mp (src ha)
      exact ⟨lo,by simpa only [zero_add] using hi⟩)
    (fun p hp => (mem_filter.mp hp).2) (fun p hp => (price p hp).1)
  have result := reduction s A z src density half price (gap.trans cap)
  exact ⟨slowFixedGapPrices β (slowDiffuseMean M.sqrt.sqrt.sqrt β z) z,result.2.2⟩

end
end Erdos708
