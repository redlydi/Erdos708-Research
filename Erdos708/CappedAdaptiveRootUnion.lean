import Erdos708.CappedAdaptiveBankGeometry
import Erdos708.CappedAdaptiveExternalExpense
import Erdos708.CappedActualRootGeometry

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- At fixed depth the bank lower bound only needs the original
long-window threshold (U^{4200}); relative marker asymptotics are
not needed for common-root target banks. -/
theorem capped_actual_adaptive_fixed_depth_bank_lower :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ s k : ℕ, 0<k → k≤M →
      let H := (M:ℝ)/k
      let U := cappedAdaptiveU M A
      (U:ℝ)^4200≤H →
      let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
      (1/4)*(H*Pu) ≤ ((cappedActualExactBank s M k U).card:ℝ) := by
  filter_upwards [capped_actual_adaptive_external_base_expense_at_cutoff (1/4) (by norm_num),
    capped_actual_adaptive_bank_geometry] with M expn geom
  intro A range lower s k kp km H U long Pu
  obtain ⟨hu,lu,_,_,_,_,_⟩ := geom A range lower (cappedAdaptivePZero M A) le_rfl
  have Ur : (1:ℝ)≤U := by exact_mod_cast (show 1≤U by omega)
  have cut : (U:ℝ)≤H := (le_self_pow₀ Ur (by omega : 4200≠0)).trans long
  have length : exp (200*21*log (U:ℝ)) ≤ H := by
    rw [show (200*21:ℝ)=((4200:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log (zero_lt_one.trans_le Ur)]
    exact long
  let R := k.primeFactors\primesTo U
  let E := (H+1)*(∑ p ∈ R, 1/(p:ℝ))+(R.card:ℝ)
  let α := 5*exp (9/10)*exp (-90*21)
  have penalty : E≤(1/4)*(H*Pu) := expn A range lower k kp km hu cut
  have base := (capped_actual_exact_bank_bounds s M k U 21 kp hu lu (by norm_num) length).1
  change (1-α)*(H*Pu)-E ≤ ((cappedActualExactBank s M k U).card:ℝ) at base
  have mass0 : 0≤H*Pu := mul_nonneg (zero_le_one.trans (Ur.trans cut))
    (prod_nonneg (fun p hp => by
      have pp : p.Prime := (mem_filter.mp hp).2
      have p1 : (1:ℝ)≤p := by exact_mod_cast pp.one_lt.le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr p1)))
  have sieveBudget := mul_le_mul_of_nonneg_right (slow_sieve_error_half 21 (by norm_num)) mass0
  change α*(H*Pu) ≤ (1/2)*(H*Pu) at sieveBudget
  refine le_trans ?_ base
  apply sub_nonpos.mp
  rw [show (1/4:ℝ)*(H*Pu)-((1-α)*(H*Pu)-E) =
    (E+α*(H*Pu))-((1/4:ℝ)*(H*Pu)+(1/2:ℝ)*(H*Pu)) by ring]
  exact sub_nonpos.mpr (add_le_add penalty sieveBudget)

/-- The §6 common-root second moment at the actual parameters and
fixed-depth capacity. In particular its single-bank lower condition
is discharged for the actual anchor banks. -/
theorem capped_actual_adaptive_common_root_union :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      ∀ (P : Finset (ℕ×ℕ)) (F : Finset (Finset (ℕ×ℕ))) (q : ℕ×ℕ)
        (s h N R : ℕ),
      0<h → h*U^4200*N≤M →
      (∀ p : ℕ, p.Prime → p ∣ h → p≤U) →
      (∀ a ∈ P, a.1.Prime ∧ U<a.1 ∧ 0<a.2) →
      q∈P →
      (∀ D ∈ F, D⊆P ∧ D.card≤R ∧ q∈D ∧
        (D.prod cappedActualAtomValue)^2≤N*cappedActualAtomValue q ∧
        Set.InjOn Prod.fst (↑D : Set (ℕ×ℕ))) →
      let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
      let H := (M:ℝ)/h*Pu
      let C := 72*exp (1+log 4/log 2-log (log 2)+2/log 2)
      let banks := fun D : Finset (ℕ×ℕ) =>
        cappedActualExactBank s M (h*D.prod cappedActualAtomValue) U
      let S := H*∑ D ∈ F, (1:ℝ)/(D.prod cappedActualAtomValue:ℕ)
      ((1/4)*S)^2 ≤ ((F.biUnion banks).card:ℝ)*
        (C*(2:ℝ)^R*exp (∑ p ∈ P, (1:ℝ)/(cappedActualAtomValue p:ℕ))*S) := by
  filter_upwards [capped_actual_adaptive_fixed_depth_bank_lower,capped_actual_adaptive_bank_geometry]
    with M low geom
  intro A range lower U P F q s h N R hp cap smooth pr qp fam Pu H C banks S
  obtain ⟨hu,_,_,_,_,_,_⟩ := geom A range lower (cappedAdaptivePZero M A) le_rfl
  have up : 0<U := by omega
  have pow1 : 1≤U^4200 := Nat.pow_pos up
  have oneU : U≤U^4200 := by
    calc U = U^1 := (pow_one U).symm
         _ ≤ U^4200 := Nat.pow_le_pow_right up (by decide)
  have cap1 : h*U*N≤M := (Nat.mul_le_mul_right N (Nat.mul_le_mul_left h oneU)).trans cap
  apply capped_actual_common_root_union P F q s M h U N R (1/4) hp hu cap1 (by norm_num)
     smooth pr qp fam
  intro D hd
  let d := D.prod cappedActualAtomValue
  have dp : 0<d := prod_pos (fun p pp => pow_pos (pr p ((fam D hd).1 pp)).1.pos _)
  have qpos : 0<cappedActualAtomValue q := pow_pos (pr q qp).1.pos _
  have qd : cappedActualAtomValue q ∣ d := dvd_prod_of_mem _ (fam D hd).2.2.1
  have square : d^2≤N*cappedActualAtomValue q := (fam D hd).2.2.2.1
  have dN : d≤N := by simpa only [Nat.lcm_self] using
    full_atom_common_root_lcm d d (cappedActualAtomValue q) N qpos qd qd square square
  have capD : h*U^4200*d≤M := (Nat.mul_le_mul_left _ dN).trans cap
  have kp : 0<h*d := Nat.mul_pos hp dp
  have kM : h*d≤M := calc
    h*d = h*1*d := by simp
    _ ≤ h*U^4200*d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left h pow1)
    _ ≤ M := capD
  have len : (U:ℝ)^4200≤(M:ℝ)/↑(h*d) := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr kp)).mpr
    have hc : ((h:ℝ)*(U:ℝ)^4200)*(d:ℝ)≤M := by exact_mod_cast capD
    push_cast
    calc
      _ = ((h:ℝ)*(U:ℝ)^4200)*(d:ℝ) := by ring
      _ ≤ _ := hc
  have base := low A range lower s (h*d) kp kM len
  change (1/4)*((M:ℝ)/↑(h*d)*Pu) ≤ ((banks D).card:ℝ) at base
  change (1/4)*(H/(d:ℝ)) ≤ _
  dsimp only [H]
  push_cast at base
  exact (by convert base using 1; ring)

end
end Erdos708
