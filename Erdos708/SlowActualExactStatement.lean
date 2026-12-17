import Erdos708.SlowActualIntegerGlue

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §11 stated on the original variables: uniform integer cover with
independent minimum cardinality and deficit, and no lower speed law. -/
theorem slow_actual_near_dense_cover_of_adaptive
    (adaptive : ∀ ε : ℝ, 0<ε → ∃ R : ℝ, 1≤R ∧
      ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (B : Finset ℕ) (z : ℕ→ℝ),
        B⊆window 0 M → B.Nonempty →
        (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
        cappedAdaptiveT M B≤(3/10:ℝ)*log (M:ℝ) →
        R^2*(log (log (log (M:ℝ))))^2≤cappedAdaptiveT M B →
        objective B (window s M) (cappedActualLoad M z)≤(2+ε)*(B.card:ℝ))
    (ε : ℝ) (ep : 0<ε) :
    ∃ n₀ : ℕ, ∃ t₀ : ℝ, ∀ (s M : ℕ) (A : Finset ℕ),
      A⊆window 0 M → n₀≤A.card →
      t₀≤log ((M:ℝ)/A.card) → log ((M:ℝ)/A.card)≤2*log (log (M:ℝ)) →
      (tau A (window s M):ℝ)≤(2+ε)*(A.card:ℝ) := by
  let e := min ε 1
  have e0 : 0<e := lt_min ep zero_lt_one
  have e1 : e≤1 := min_le_right _ _
  obtain ⟨N,T,H⟩ := slow_actual_integer_uniform_from_adaptive e e0 e1
    (adaptive (e/4) (by positivity))
  refine ⟨max N 1,max T (log 4),?_⟩
  intro s M A src Nle lower upper
  have ap : 0<A.card := zero_lt_one.trans_le ((le_max_right _ _).trans Nle)
  have arp : (0:ℝ)<A.card := Nat.cast_pos.mpr ap
  obtain ⟨a,ma⟩ := card_pos.mp ap
  have hw := mem_Ioc.mp (src ma)
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have h4 : 4*A.card≤M := by
    have q := exp_le_exp.mpr ((le_max_right T (log 4)).trans lower)
    rw [exp_log (by norm_num : (0:ℝ)<4),exp_log (div_pos mr arp)] at q
    exact_mod_cast (le_div_iff₀ arp).mp q
  exact (H A.card (log ((M:ℝ)/A.card)) ((le_max_left _ _).trans Nle)
    ((le_max_left _ _).trans lower) s M A rfl h4 src rfl upper).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left (min_le_left ε (1:ℝ)) 2) arp.le)

end
end Erdos708
