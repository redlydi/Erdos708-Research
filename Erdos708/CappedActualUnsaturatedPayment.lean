import Erdos708.CappedActualAssembly
import Erdos708.CappedActualPredecessor
import Erdos708.DenseAndRarePayments

namespace Erdos708
open Finset

/-- Sum the second-largest regular singleton charges in one expanded
unsaturated profile. The capacity premise counts the actual label fiber. -/
theorem capped_unsaturated_singleton_profile_payment
    (A T G : Finset ℕ) (s M h e U : ℕ) (label : ℕ → ℕ)
    (z Y : ℕ → ℝ) (s' σ ε : ℝ)
    (hp : 0 < h) (ep : 0 < e) (su : s' ≤ 1) (en : 0 ≤ ε)
    (regular : ∀ q ∈ G, q.Prime ∧ ¬q ∣ h*e ∧ 0 ≤ z q)
    (sub : ∀ a ∈ A, label a ∈ G)
    (pay : ∀ a ∈ A, max (Y a-2) 0 ≤ max (s'+z (label a)-1) 0+σ) :
    let bank := fun q : ℕ => cappedActualExactBank s M (h*e*q) U ∩ T
    let R := fun b : ℕ => G.filter (fun q => b.factorization q = 1)
    (∀ q ∈ G, (((A.filter (fun a => label a = q)).card):ℝ) ≤
      (1+ε)*((bank q).card:ℝ)) →
    (∑ a ∈ A, max (Y a-2) 0) ≤
      (1+ε)*(∑ b ∈ T, max (s'+(R b).sum z-1) 0)+σ*(A.card:ℝ) := by
  classical
  intro bank R cap
  let c := 1-s'
  let w (q : ℕ) := max (z q-c) 0
  have w0 (q : ℕ) : 0 ≤ w q := le_max_right _ _
  have subBank (q : ℕ) : bank q ⊆ T := inter_subset_right
  have fact (q : ℕ) (qG : q ∈ G) (b : ℕ) (hb : b ∈ bank q) :
      q ∈ R b := by
    obtain ⟨pq,no,_⟩ := regular q qG
    have peq : (h*e*q).factorization q = 1 := by
      rw [Nat.factorization_mul (Nat.mul_pos hp ep).ne' pq.ne_zero,
        Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd no,
        pq.factorization_self,zero_add]
    refine mem_filter.mpr ⟨qG,?_⟩
    exact (capped_actual_exact_bank_valuation s M _ U b q
      (Nat.mul_pos (Nat.mul_pos hp ep) pq.pos) pq (dvd_mul_left _ _)
      (mem_inter.mp hb).1).trans peq
  have source : (∑ a ∈ A, max (Y a-2) 0) ≤
       (∑ a ∈ A, w (label a))+σ*(A.card:ℝ) := by
    have one (a : ℕ) (ha : a ∈ A) :
        max (Y a-2) 0 ≤ w (label a)+σ := by
      have eq : s'+z (label a)-1 = z (label a)-c := by dsimp [c]; ring
      simpa only [w,← eq] using pay a ha
    refine (sum_le_sum one).trans_eq ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm (A.card:ℝ)]
  have split : (∑ a ∈ A, w (label a)) =
      ∑ q ∈ G, w q*(((A.filter (fun a => label a = q)).card):ℝ) := by
    rw [← sum_fiberwise_of_maps_to sub]
    refine sum_congr rfl fun q _ => ?_
    have eq (a : ℕ) (ha : a ∈ A.filter (fun a => label a = q)) :
        w (label a) = w q := congrArg w (mem_filter.mp ha).2
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_comm]
  have target : (∑ q ∈ G, w q*((bank q).card:ℝ)) ≤
      ∑ b ∈ T, max (s'+(R b).sum z-1) 0 := by
    have eq (q : ℕ) : w q*((bank q).card:ℝ) =
        ∑ b ∈ T, if b ∈ bank q then w q else 0 := by
      rw [← sum_filter,show T.filter (fun b => b ∈ bank q) = bank q from
        (by ext b; exact ⟨fun hb => (mem_filter.mp hb).2,fun hb => mem_filter.mpr ⟨subBank q hb,hb⟩⟩),
        sum_const,nsmul_eq_mul,mul_comm]
    simp_rw [eq]
    rw [sum_comm]
    refine sum_le_sum fun b _ => ?_
    rw [← sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg (fun q hq =>
      fact q (mem_filter.mp hq).1 b (mem_filter.mp hq).2) (fun q _ _ => w0 q)).trans ?_
    have hh := rare_hinge_sum (R b) z c (by dsimp [c]; linarith)
      (fun q hq => (regular q (mem_filter.mp hq).1).2.2)
    have ee : (R b).sum z-c = s'+(R b).sum z-1 := by dsimp [c]; ring
    rw [ee] at hh
    exact hh
  have mult : (∑ q ∈ G, w q*(((A.filter (fun a => label a = q)).card):ℝ)) ≤
      (1+ε)*(∑ q ∈ G, w q*((bank q).card:ℝ)) := by
    rw [mul_sum]
    exact sum_le_sum fun q hq => (mul_le_mul_of_nonneg_left (cap q hq) (w0 q)).trans_eq (by ring)
  exact source.trans (add_le_add_right
    (split.le.trans (mult.trans (mul_le_mul_of_nonneg_left target (by linarith)))) _)

end Erdos708
