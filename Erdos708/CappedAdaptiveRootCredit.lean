import Erdos708.CappedAdaptiveRootUnion
import Erdos708.CappedActualRootCredit

namespace Erdos708
open Finset Filter
noncomputable section

/-- The actual adaptive Eq. (14) transfer with the one-bank lower bound discharged. -/
theorem capped_actual_adaptive_common_root_credit_transfer :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      ∀ (s R : ℕ) (T : Finset ℕ)
    (J : Finset (ℕ × (ℕ × ℕ))) (P : Finset (ℕ × ℕ))
    (F : ℕ × (ℕ × ℕ) → Finset (Finset (ℕ × ℕ))) (N : ℕ × (ℕ × ℕ) → ℕ)
    (z : ℕ → ℝ) (σ θ b₀ : ℝ),
    0 < σ → 0 < θ → 0 ≤ b₀ →
    (∀ p ∈ primesTo M, 0 ≤ z p) →
    (∀ a ∈ P, a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2) →
    (∀ k ∈ J, 0 < k.1 ∧ k.1*U^4200*N k ≤ M ∧ k.2 ∈ P ∧
      (∀ p : ℕ, p.Prime → p ∣ k.1 → p ≤ U) ∧ θ ≤ cappedActualAtomPrice z k.2 ∧
      cappedActualLoad M z k.1 < 1) →
    (∀ k ∈ J, ∀ D ∈ F k, D ⊆ P ∧ D.card ≤ R ∧ k.2 ∈ D ∧
      (D.prod cappedActualAtomValue)^2 ≤ N k*cappedActualAtomValue k.2 ∧
      Set.InjOn Prod.fst (↑D : Set (ℕ × ℕ)) ∧
      1+σ ≤ cappedActualLoad M z (k.1*D.prod cappedActualAtomValue)) →
    let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let H := fun k : ℕ × (ℕ × ℕ) => (M:ℝ)/k.1*V
    let C := 72*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let S := fun k => H k*∑ D ∈ F k, (1:ℝ)/(D.prod cappedActualAtomValue : ℕ)
    (T.card:ℝ) ≤ b₀*(∑ k ∈ J, S k) →
    (T.card:ℝ) ≤
      (b₀*(C*(2:ℝ)^R*Real.exp (∑ p ∈ P, (1:ℝ)/cappedActualAtomValue p)/(1/4:ℝ)^2)*((1+σ)/σ)/θ)*
      (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
          max (cappedActualLoad M z b-1) 0) := by
  filter_upwards [capped_actual_adaptive_fixed_depth_bank_lower,capped_actual_adaptive_bank_geometry]
    with M low geom
  intro A range lower U s R T J P F N z σ θ b₀ sp tp bn price pr base fam V H C S demand
  obtain ⟨hu,_,_,_,_,_,_⟩ := geom A range lower (cappedAdaptivePZero M A) le_rfl
  have up : 0 < U := by omega
  have pow1 : 1 ≤ U^4200 := Nat.pow_pos up
  have oneU : U ≤ U^4200 := by
    calc U = U^1 := (pow_one U).symm
         _ ≤ U^4200 := Nat.pow_le_pow_right up (by decide)
  have simple (k : ℕ × (ℕ × ℕ)) (hk : k ∈ J) : k.1*U*N k ≤ M :=
    (Nat.mul_le_mul_right (N k) (Nat.mul_le_mul_left k.1 oneU)).trans (base k hk).2.1
  apply capped_actual_common_root_credit_transfer M U s R T J P F N z σ θ (1/4) b₀
    hu sp tp (by norm_num) bn price pr (fun k hk =>
      ⟨(base k hk).1,simple k hk,(base k hk).2.2⟩) fam _ demand
  intro k hk D hd
  let d := D.prod cappedActualAtomValue
  let q := k.2
  let h := k.1
  have hp := (base k hk).1
  have atomPrime (p : ℕ × ℕ) (pp : p ∈ P) : p.1.Prime := (mem_filter.mp (pr p pp).1).2
  have dp : 0 < d := prod_pos (fun p pp => pow_pos (atomPrime p ((fam k hk D hd).1 pp)).pos _)
  have qpos : 0 < cappedActualAtomValue q := pow_pos (atomPrime q (base k hk).2.2.1).pos _
  have qd : cappedActualAtomValue q ∣ d := dvd_prod_of_mem _ (fam k hk D hd).2.2.1
  have square : d^2 ≤ N k*cappedActualAtomValue q := (fam k hk D hd).2.2.2.1
  have dN : d ≤ N k := by simpa only [Nat.lcm_self] using
    full_atom_common_root_lcm d d (cappedActualAtomValue q) (N k) qpos qd qd square square
  have capD : h*U^4200*d ≤ M := (Nat.mul_le_mul_left _ dN).trans (base k hk).2.1
  have kp : 0 < h*d := Nat.mul_pos hp dp
  have kM : h*d ≤ M := calc
    h*d = h*1*d := by simp
    _ ≤ h*U^4200*d := Nat.mul_le_mul_right d (Nat.mul_le_mul_left h pow1)
    _ ≤ M := capD
  have len : (U:ℝ)^4200 ≤ (M:ℝ)/↑(h*d) := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr kp)).mpr
    have hc : ((h:ℝ)*(U:ℝ)^4200)*(d:ℝ) ≤ M := by exact_mod_cast capD
    push_cast
    calc
      _ = ((h:ℝ)*(U:ℝ)^4200)*(d:ℝ) := by ring
      _ ≤ _ := hc
  have target := low A range lower s (h*d) kp kM len
  change (1/4)*((M:ℝ)/↑(h*d)*V) ≤ ((cappedActualExactBank s M (h*d) U).card:ℝ) at target
  change (1/4)*(H k/(d:ℝ)) ≤ _
  dsimp only [H,h]
  push_cast at target
  exact (by convert target using 1; ring)

end
end Erdos708
