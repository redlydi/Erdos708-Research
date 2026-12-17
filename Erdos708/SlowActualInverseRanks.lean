import Erdos708.SlowActualFixedGap
import Erdos708.SlowActualInverseMass

namespace Erdos708
open Finset Real
open scoped Classical
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§10, final paragraph before the remaining open residual problem.

The divisors and residual below are exactly the active external divisors
and second-largest-prime residual in `slow_actual_inverse_residual_mass`.
Their rank is bounded by `slowFixedGapRank`, so the exponential moment
from (12) controls the discarded rank tail uniformly in the cutoff.
The elementary inequality r^2 <= 2*exp(r) makes the uniform-integrability
step explicit. Density converts its canonical M normalization to n.

All retained sets are supplied by the parent assembly. No restriction
is imposed on omitted low-price or zero-price factors. This is the
necessary finite-rank reduction, not a bound on the remaining residual.
Candidate pending parent CI compilation and foundational review.
-/

/-- The actual positive-price external divisors used in (14). -/
def slowActualInverseDivisors (M U : ℕ) (z : ℕ → ℝ) (a : ℕ) : Finset ℕ :=
  ((primesTo M).filter (fun p => U < p ∧ 0 < z p)).filter (· ∣ a)

/-- This counts distinct priced external bases only. -/
def slowActualInverseRank (M U : ℕ) (z : ℕ → ℝ) (a : ℕ) : ℕ :=
  (slowActualInverseDivisors M U z a).card

def slowActualInverseSecond (M U : ℕ) (z : ℕ → ℝ) (a : ℕ) : ℕ :=
  let S := slowActualInverseDivisors M U z a
  (S.erase (S.sup id)).sup id

/-- The same guarded second-largest residual as in InverseMass. -/
def slowActualInverseResidual (M U : ℕ) (z : ℕ → ℝ) (a : ℕ) : ℝ :=
  if 2 ≤ slowActualInverseRank M U z a then
    max ((slowActualInverseDivisors M U z a).sum z-
      z (slowActualInverseSecond M U z a)-1) 0 else 0

/-- The retained rows in the original bounded priced-rank conclusion. -/
def slowActualInverseRankRows (M U R : ℕ) (z : ℕ → ℝ) (D : Finset ℕ) : Finset ℕ :=
  D.filter (fun a => 3 ≤ slowActualInverseRank M U z a ∧
    slowActualInverseRank M U z a ≤ R)

private theorem slow_inverse_ranks_sup_mem (S : Finset ℕ) (ne : S.Nonempty) :
    S.sup id ∈ S := by
  obtain ⟨p,hp,eq⟩ := exists_mem_eq_sup S ne id
  simpa only [eq,id_eq] using hp

/-- The external priced rank is dominated by the exact active rank in (12). -/
theorem slow_actual_inverse_rank_le_active (M U a : ℕ) (z : ℕ → ℝ) :
    slowActualInverseRank M U z a ≤ slowFixedGapRank M z a := by
  unfold slowActualInverseRank slowActualInverseDivisors
    slowFixedGapRank slowFixedGapActive
  apply card_le_card
  intro p hp
  obtain ⟨pp,pd⟩ := mem_filter.mp hp
  obtain ⟨pm,pu,zp⟩ := mem_filter.mp pp
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨pm,zp⟩,pd⟩

theorem slow_actual_inverse_residual_nonneg (M U a : ℕ) (z : ℕ → ℝ) :
    0 ≤ slowActualInverseResidual M U z a := by
  unfold slowActualInverseResidual
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- With fewer than three priced external factors the residual is zero.
At rank two, removing the second prime leaves a price at most one. -/
theorem slow_actual_inverse_residual_zero_of_rank_lt_three
    (M U a : ℕ) (z : ℕ → ℝ)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (small : slowActualInverseRank M U z a < 3) :
    slowActualInverseResidual M U z a = 0 := by
  let S := slowActualInverseDivisors M U z a
  change (if 2 ≤ S.card then
    max (S.sum z-z ((S.erase (S.sup id)).sup id)-1) 0 else 0) = 0
  by_cases many : 2 ≤ S.card
  · rw [if_pos many]
    have smallS : S.card < 3 := small
    let p₁ := S.sup id
    have p₁s : p₁ ∈ S := slow_inverse_ranks_sup_mem S
      (card_pos.mp (by omega))
    let T := S.erase p₁
    have cardT : T.card = 1 := by
      dsimp only [T]
      rw [card_erase_of_mem p₁s]
      omega
    let p₂ := T.sup id
    have p₂t : p₂ ∈ T := slow_inverse_ranks_sup_mem T
      (card_pos.mp (by simpa only [cardT] using (show 0 < (1:ℕ) by norm_num)))
    have empty : T.erase p₂ = ∅ := card_eq_zero.mp (by
      rw [card_erase_of_mem p₂t,cardT])
    have sumT : T.sum z = z p₂ := by
      have eq := sum_erase_add T z p₂t
      rw [empty,sum_empty,zero_add] at eq
      exact eq.symm
    have sumS : S.sum z = z p₂+z p₁ := by
      have eq := sum_erase_add S z p₁s
      change T.sum z+z p₁ = S.sum z at eq
      rw [sumT] at eq
      exact eq.symm
    have pm : p₁ ∈ primesTo M :=
      (mem_filter.mp (mem_filter.mp p₁s).1).1
    have cap := (price p₁ pm).2
    change max (S.sum z-z p₂-1) 0 = 0
    exact max_eq_right (by linarith only [sumS,cap])
  · rw [if_neg many]

/-- Each residual is at most its actual priced external rank. -/
theorem slow_actual_inverse_residual_le_rank (M U a : ℕ) (z : ℕ → ℝ)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) :
    slowActualInverseResidual M U z a ≤ (slowActualInverseRank M U z a:ℝ) := by
  let S := slowActualInverseDivisors M U z a
  change (if 2 ≤ S.card then
    max (S.sum z-z ((S.erase (S.sup id)).sup id)-1) 0 else 0) ≤ (S.card:ℝ)
  have pm (p : ℕ) (hp : p ∈ S) : p ∈ primesTo M :=
    (mem_filter.mp (mem_filter.mp hp).1).1
  by_cases many : 2 ≤ S.card
  · rw [if_pos many]
    let p₁ := S.sup id
    have p₁s : p₁ ∈ S := slow_inverse_ranks_sup_mem S
      (card_pos.mp (by omega))
    let T := S.erase p₁
    have tn : T.Nonempty := card_pos.mp (by
      dsimp only [T]
      rw [card_erase_of_mem p₁s]
      omega)
    let p₂ := T.sup id
    have p₂t : p₂ ∈ T := slow_inverse_ranks_sup_mem T tn
    have nonneg : 0 ≤ z p₂ := (price p₂ (pm p₂ (mem_of_mem_erase p₂t))).1
    have total : S.sum z ≤ (S.card:ℝ) := by
      calc
        _ ≤ ∑ _p ∈ S, (1:ℝ) := sum_le_sum (fun p hp => (price p (pm p hp)).2)
        _ = _ := by simp
    change max (S.sum z-z p₂-1) 0 ≤ (S.card:ℝ)
    exact max_le (by linarith only [total,nonneg]) (Nat.cast_nonneg _)
  · rw [if_neg many]
    exact Nat.cast_nonneg _

/-- The finite uniform-integrability estimate used in §10. Its right
side is exactly the canonical active priced-rank moment from (12). -/
theorem slow_actual_inverse_rank_tail_moment (M U R : ℕ) (D : Finset ℕ)
    (z : ℕ → ℝ) (src : D ⊆ window 0 M) :
    (R:ℝ)*(∑ a ∈ D.filter (fun a => R < slowActualInverseRank M U z a),
      (slowActualInverseRank M U z a:ℝ)) ≤
      2*(∑ b ∈ window 0 M, Real.exp (slowFixedGapRank M z b:ℝ)) := by
  let T := D.filter (fun a => R < slowActualInverseRank M U z a)
  have point (a : ℕ) (ha : a ∈ T) :
      (R:ℝ)*(slowActualInverseRank M U z a:ℝ) ≤
        2*Real.exp (slowFixedGapRank M z a:ℝ) := by
    have large : (R:ℝ) ≤ (slowActualInverseRank M U z a:ℝ) := by
      exact_mod_cast (Nat.le_of_lt (mem_filter.mp ha).2)
    have factorial := Real.pow_div_factorial_le_exp (slowActualInverseRank M U z a:ℝ)
      (show 0 ≤ (slowActualInverseRank M U z a:ℝ) from Nat.cast_nonneg _) 2
    norm_num [Nat.factorial] at factorial
    have exponential : Real.exp (slowActualInverseRank M U z a:ℝ) ≤
        Real.exp (slowFixedGapRank M z a:ℝ) :=
      Real.exp_le_exp.mpr (by exact_mod_cast slow_actual_inverse_rank_le_active M U a z)
    calc
      _ ≤ (slowActualInverseRank M U z a:ℝ)*(slowActualInverseRank M U z a:ℝ) :=
        mul_le_mul_of_nonneg_right large (Nat.cast_nonneg _)
      _ ≤ 2*Real.exp (slowFixedGapRank M z a:ℝ) := by
        nlinarith only [factorial,exponential]
  have sub : T ⊆ window 0 M := fun a ha => src (mem_filter.mp ha).1
  calc
    _ = ∑ a ∈ T, (R:ℝ)*(slowActualInverseRank M U z a:ℝ) := by rw [mul_sum]
    _ ≤ ∑ a ∈ T, 2*Real.exp (slowFixedGapRank M z a:ℝ) := sum_le_sum point
    _ = 2*(∑ a ∈ T, Real.exp (slowFixedGapRank M z a:ℝ)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => (Real.exp_pos _).le))
      (by norm_num)

/-- §10, fixed rank cutoff from the moment in (12). R is chosen before
M, the external cutoff, the witness, and the retained source subset.
Both the rank cost and the residual cost of its tail are at most εn/8.
If the full residual is at least εn/4, the bounded-rank rows keep εn/8
and occupy a positive fraction at least ε/(8R) of the original source. -/
theorem slow_actual_inverse_ranks_from_moment (β ρ₀ ε : ℝ)
    (rp : 0 < ρ₀) (ep : 0 < ε) :
    ∃ R : ℕ, 3 ≤ R ∧
      ∀ (M U : ℕ) (A D : Finset ℕ) (z : ℕ → ℝ),
        0 < M → D ⊆ A → A ⊆ window 0 M → ρ₀*(M:ℝ) ≤ A.card →
        (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
        (∑ b ∈ window 0 M, Real.exp (slowFixedGapRank M z b:ℝ))/(M:ℝ) ≤
          Real.exp (Real.exp 1*(8/β)) →
        let r := slowActualInverseRank M U z
        let δ := slowActualInverseResidual M U z
        let B := slowActualInverseRankRows M U R z D
        (∑ a ∈ D.filter (fun a => R < r a), (r a:ℝ)) ≤ ε*(A.card:ℝ)/8 ∧
        (∑ a ∈ D.filter (fun a => R < r a), δ a) ≤ ε*(A.card:ℝ)/8 ∧
        (ε*(A.card:ℝ)/4 ≤ ∑ a ∈ D, δ a →
          ε*(A.card:ℝ)/8 ≤ ∑ a ∈ B, δ a ∧
          ε/(8*(R:ℝ))*(A.card:ℝ) ≤ (B.card:ℝ) ∧ B.Nonempty) := by
  let K := Real.exp (Real.exp 1*(8/β))
  obtain ⟨R,large⟩ := exists_nat_gt (max (3:ℝ) (16*K/(ε*ρ₀)))
  have three : 3 ≤ R := by
    have bound : (3:ℝ) ≤ R := (le_max_left _ _).trans large.le
    exact_mod_cast bound
  have Rpos : (0:ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have coefficient : 16*K ≤ ε*ρ₀*(R:ℝ) := by
    have bound : 16*K/(ε*ρ₀) ≤ (R:ℝ) := (le_max_right _ _).trans large.le
    have paid := (div_le_iff₀ (mul_pos ep rp)).mp bound
    nlinarith only [paid]
  refine ⟨R,three,?_⟩
  intro M U A D z mp srcD srcA density price moment r δ B
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  have np : (0:ℝ) < A.card := (mul_pos rp mr).trans_le density
  have canonical : D ⊆ window 0 M := srcD.trans srcA
  have expTotal : (∑ b ∈ window 0 M, Real.exp (slowFixedGapRank M z b:ℝ)) ≤
      K*(M:ℝ) := (div_le_iff₀ mr).mp moment
  have scaled := (slow_actual_inverse_rank_tail_moment M U R D z canonical).trans
    (mul_le_mul_of_nonneg_left expTotal (show (0:ℝ) ≤ 2 by norm_num))
  have budget : 2*(K*(M:ℝ)) ≤ (R:ℝ)*(ε*(A.card:ℝ)/8) := by
    have cm := mul_le_mul_of_nonneg_right coefficient mr.le
    have dn := mul_le_mul_of_nonneg_left density
      (mul_nonneg ep.le Rpos.le)
    nlinarith only [cm,dn]
  have tail : (∑ a ∈ D.filter (fun a => R < r a), (r a:ℝ)) ≤ ε*(A.card:ℝ)/8 :=
    (mul_le_mul_left Rpos).mp (scaled.trans budget)
  have residualTail : (∑ a ∈ D.filter (fun a => R < r a), δ a) ≤ ε*(A.card:ℝ)/8 :=
    (sum_le_sum (fun a _ => slow_actual_inverse_residual_le_rank M U a z price)).trans tail
  refine ⟨tail,residualTail,?_⟩
  intro full
  have partition : (∑ a ∈ D, δ a) = (∑ a ∈ B, δ a)+
      (∑ a ∈ D.filter (fun a => R < r a), δ a) := by
    change (∑ a ∈ D, δ a) =
      (∑ a ∈ D.filter (fun a => 3 ≤ r a ∧ r a ≤ R), δ a)+
        (∑ a ∈ D.filter (fun a => R < r a), δ a)
    simp only [sum_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    by_cases upper : r a ≤ R
    · by_cases lower : 3 ≤ r a
      · simp [upper,lower,not_lt_of_ge upper]
      · have zero : δ a = 0 := slow_actual_inverse_residual_zero_of_rank_lt_three
          M U a z price (Nat.lt_of_not_ge lower)
        simp [upper,lower,not_lt_of_ge upper,zero]
    · simp [upper,Nat.lt_of_not_ge upper]
  have kept : ε*(A.card:ℝ)/8 ≤ ∑ a ∈ B, δ a := by
    linarith only [full,partition,residualTail]
  have cap : (∑ a ∈ B, δ a) ≤ (R:ℝ)*(B.card:ℝ) := by
    calc
      _ ≤ ∑ _a ∈ B, (R:ℝ) := sum_le_sum (fun a ha =>
        (slow_actual_inverse_residual_le_rank M U a z price).trans
          (by exact_mod_cast (mem_filter.mp ha).2.2))
      _ = _ := by simp [mul_comm]
  have fraction : ε/(8*(R:ℝ))*(A.card:ℝ) ≤ (B.card:ℝ) := by
    apply (mul_le_mul_left Rpos).mp
    calc
      (R:ℝ)*(ε/(8*(R:ℝ))*(A.card:ℝ)) = ε*(A.card:ℝ)/8 := by
        field_simp [Rpos.ne'] <;> ring
      _ ≤ (R:ℝ)*(B.card:ℝ) := kept.trans cap
  have posCard : (0:ℝ) < B.card :=
    (mul_pos (div_pos ep (mul_pos (by norm_num) Rpos)) np).trans_le fraction
  exact ⟨kept,fraction,card_pos.mp (by exact_mod_cast posCard)⟩

/-- The original capped price-floor interface: obtain the moment from
FixedGap itself, then apply the fixed-R reduction above. The source
subset D may encode all the parent assembly's retention conditions. -/
theorem slow_actual_inverse_ranks_of_price_floor (β ρ₀ ε : ℝ)
    (bp : 0 < β) (rp : 0 < ρ₀) (ep : 0 < ε) :
    ∃ R : ℕ, 3 ≤ R ∧
      ∀ (M s U : ℕ) (A D : Finset ℕ) (z : ℕ → ℝ),
        0 < M → D ⊆ A → A ⊆ window 0 M → ρ₀*(M:ℝ) ≤ A.card →
        2*A.card ≤ M →
        (∀ p ∈ primesTo M, z p = 0 ∨ (β ≤ z p ∧ z p ≤ 1)) →
        0 ≤ objective A (window s M) (slowActualLoad M z) →
        let r := slowActualInverseRank M U z
        let δ := slowActualInverseResidual M U z
        let B := slowActualInverseRankRows M U R z D
        (∑ a ∈ D.filter (fun a => R < r a), (r a:ℝ)) ≤ ε*(A.card:ℝ)/8 ∧
        (∑ a ∈ D.filter (fun a => R < r a), δ a) ≤ ε*(A.card:ℝ)/8 ∧
        (ε*(A.card:ℝ)/4 ≤ ∑ a ∈ D, δ a →
          ε*(A.card:ℝ)/8 ≤ ∑ a ∈ B, δ a ∧
          ε/(8*(R:ℝ))*(A.card:ℝ) ≤ (B.card:ℝ) ∧ B.Nonempty) := by
  obtain ⟨R,three,uniform⟩ := slow_actual_inverse_ranks_from_moment β ρ₀ ε rp ep
  refine ⟨R,three,?_⟩
  intro M s U A D z mp srcD srcA density half floor good
  have price (p : ℕ) (hp : p ∈ primesTo M) : 0 ≤ z p ∧ z p ≤ 1 := by
    rcases floor p hp with zero | bounds
    · simp [zero]
    · exact ⟨bp.le.trans bounds.1,bounds.2⟩
  exact uniform M U A D z mp srcD srcA density price
    (slow_actual_priced_rank_exponential A s M β z mp bp srcA half floor good)

end
end Erdos708
