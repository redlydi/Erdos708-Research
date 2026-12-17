import Erdos708.SlowActualSaturation
import Erdos708.SlowActualRanks

namespace Erdos708
open Finset Filter
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§5 (8). Saturation and the margin-one total-rank exclusion bound the
same actual unsaturated penalty used in the second rank pruning.
-/

/-- §5 (8): the actual unsaturated penalty after the margin-one rank
exclusion, retaining the full prices of both source exception classes. -/
theorem slow_actual_unsaturated_penalty_budget
    (s M U : ℕ) (A D : Finset ℕ) (x R : ℝ) (z : ℕ → ℝ)
    (src : A ⊆ window 0 M) (sub : D ⊆ A)
    (half : 2*A.card ≤ M) (ne : A.Nonempty)
    (hu : 2 ≤ U) (um : U ≤ M) (vl : 20 ≤ Real.log (U:ℝ)) (xl : 21 ≤ x)
    (rn : 0 ≤ R) (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (sf : ∀ a ∈ D, ∀ p ∈ primesTo M, U < p → ¬p^2 ∣ a)
    (long : ∀ a ∈ D,
      Real.exp (200*x*Real.log (U:ℝ))^2 ≤ (M:ℝ)/slowActualProfile U a)
    (good : 0 ≤ objective A (window s M) (slowActualLoad M z)) :
    let profile := slowActualProfile U
    let core := slowActualLoad U z
    let Z := slowActualLoad M z
    let Q := (primesTo M).filter (fun p => U < p)
    let T := D.filter (fun a => core (profile a) < 1)
    let H := T.filter (fun a => 3 < Z a ∧ R < ((Q.filter (· ∣ a/profile a)).card:ℝ))
    (∑ b ∈ (window s M).filter (fun b => core (profile b) < 1), max (Z b-1) 0) ≤
      (5+R)*(A.card:ℝ)+
        4*(5*Real.exp (9/10)*Real.exp (-90*x))*
          ((A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card)))+
        (∑ a ∈ A\D, Z a)+(∑ a ∈ H, Z a) := by
  classical
  intro profile core Z Q T H
  let S := D.filter (fun a => 1 ≤ core (profile a))
  let Is := (window s M).filter (fun b => 1 ≤ core (profile b))
  let Iu := (window s M).filter (fun b => core (profile b) < 1)
  have sat := slow_actual_saturated_source_payment s M U A D x z
    src sub half ne hu um vl xl price sf long good
  change (∑ a ∈ S, Z a)-(∑ b ∈ Is, max (Z b-1) 0) ≤ _ at sat
  have sourceSplit : (∑ a ∈ S, Z a)+(∑ a ∈ T, Z a) = ∑ a ∈ D, Z a := by
    simpa only [S,T,not_le] using
      sum_filter_add_sum_filter_not D (fun a => 1 ≤ core (profile a)) Z
  have targetSplit : (∑ b ∈ Is, max (Z b-1) 0)+(∑ b ∈ Iu, max (Z b-1) 0) =
      ∑ b ∈ window s M, max (Z b-1) 0 := by
    simpa only [Is,Iu,not_le] using
      sum_filter_add_sum_filter_not (window s M)
        (fun b => 1 ≤ core (profile b)) (fun b => max (Z b-1) 0)
  have retainedSplit : (∑ a ∈ A\D, Z a)+(∑ a ∈ D, Z a) = ∑ a ∈ A, Z a :=
    sum_sdiff sub
  have small (a : ℕ) (ah : a ∈ T\H) : Z a ≤ 3+R := by
    obtain ⟨at',outside⟩ := mem_sdiff.mp ah
    obtain ⟨ad,unsat⟩ := mem_filter.mp at'
    by_cases low : Z a ≤ 3
    · linarith only [low,rn]
    have rank : ((Q.filter (· ∣ a/profile a)).card:ℝ) ≤ R := by
      by_contra no
      exact outside (mem_filter.mpr ⟨at',lt_of_not_ge low,lt_of_not_ge no⟩)
    have load := (slow_actual_profile_load M U a Q z um
      (mem_Ioc.mp (src (sub ad))).1 price (Subset.refl Q)).2 (sf a ad)
    have count : (Q.filter (· ∣ a/profile a)).sum z ≤
        ((Q.filter (· ∣ a/profile a)).card:ℝ) := by
      calc
        _ ≤ ∑ _p ∈ Q.filter (· ∣ a/profile a), (1:ℝ) :=
          sum_le_sum fun p pq => (price p (mem_filter.mp (mem_filter.mp pq).1).1).2
        _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one]
    change Z a = core (profile a)+(Q.filter (· ∣ a/profile a)).sum z at load
    linarith only [load,count,rank,unsat]
  have tsub : T\H ⊆ A := (sdiff_subset.trans (filter_subset _ _)).trans sub
  have count : ((T\H).card:ℝ) ≤ A.card := by exact_mod_cast card_le_card tsub
  have rest : (∑ a ∈ T\H, Z a) ≤ (3+R)*(A.card:ℝ) := by
    calc
      _ ≤ ∑ _a ∈ T\H, (3+R) := sum_le_sum small
      _ = (3+R)*((T\H).card:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left count (by linarith only [rn])
  have rankSplit : (∑ a ∈ T\H, Z a)+(∑ a ∈ H, Z a) = ∑ a ∈ T, Z a :=
    sum_sdiff (filter_subset _ _)
  have sc : (S.card:ℝ) ≤ A.card := by
    exact_mod_cast card_le_card ((filter_subset _ _).trans sub : S ⊆ A)
  change 0 ≤ (∑ a ∈ A, Z a)-(∑ b ∈ window s M, max (Z b-1) 0) at good
  change (∑ b ∈ Iu, max (Z b-1) 0) ≤ _
  linarith only [sat,sourceSplit,targetSplit,retainedSplit,rest,rankSplit,sc,good]

end
end Erdos708
