import Erdos708.CappedActualPoolSlices
import Erdos708.CappedActualPoolSymmetric

namespace Erdos708
open Finset
noncomputable section

/-- Finite form of the pool sampling step in §5 (10), after taking
an actual initial mass slice and paying the repeated-prime loss. -/
theorem capped_prime_pool_slice_rank_lower
    (P : Finset ℕ) (s M U k : ℕ) (a X : ℝ)
    (hu : 0<U) (hk : 0<k) (cubic : (k:ℝ)^3/U≤a)
    (hp : ∀ p ∈ P, p.Prime ∧ U<p) (mass : a≤reciprocalMass P)
    (hX : 0≤X)
    (cap : ∀ j ∈ ({k,k+1}:Finset ℕ), ∀ D ∈ P.powersetCard j, ((D.prod id:ℕ):ℝ)≤X) :
    ∃ Q⊆P, a≤reciprocalMass Q ∧ reciprocalMass Q≤a+1/(U:ℝ) ∧
      (M:ℝ)*((1-1/(k:ℝ))*a^k)/(k.factorial:ℝ)-X-
        (k+1:ℝ)*((M:ℝ)*(a+1/(U:ℝ))^(k+1)/((k+1).factorial:ℝ)+X)
        ≤ (((window s M).filter (fun b => (Q.filter (·∣b)).card=k)).card:ℝ) := by
  let r := a-(k:ℝ)/U
  have up : (0:ℝ)<U := Nat.cast_pos.mpr hu
  have an : 0≤a := (by positivity : 0≤(k:ℝ)^3/U).trans cubic
  obtain ⟨Q,sub,lo,hi⟩ := capped_small_prime_pool_slice P U a hu an
    (fun p pp => (hp p pp).2) mass
  change a≤reciprocalMass Q at lo
  change reciprocalMass Q≤a+1/(U:ℝ) at hi
  have atom (p : ℕ) (pp : p∈Q) : (1:ℝ)/p≤1/(U:ℝ) :=
    one_div_le_one_div_of_le up (by exact_mod_cast (hp p (sub pp)).2.le)
  have μn : 0≤reciprocalMass Q := an.trans lo
  have ⟨rn,pay⟩ := capped_prime_pool_collision_loss U k a hu hk cubic
  have room : r+(k:ℝ)*(1/(U:ℝ))≤reciprocalMass Q := by
    change a-(k:ℝ)/U+(k:ℝ)*(1/(U:ℝ))≤_
    rw [show a-(k:ℝ)/U+(k:ℝ)*(1/(U:ℝ))=a by ring]
    exact lo
  have capQ (j : ℕ) (jm : j∈({k,k+1}:Finset ℕ)) (D : Finset ℕ) (dm : D∈Q.powersetCard j) :
      ((D.prod id:ℕ):ℝ)≤X := by
    obtain ⟨ds,sz⟩ := mem_powersetCard.mp dm
    exact cap j jm D (mem_powersetCard.mpr ⟨ds.trans sub,sz⟩)
  have estimate := capped_prime_pool_exact_rank_mass_lower Q s M k
    (fun p pp => (hp p (sub pp)).1) r (1/(U:ℝ)) X rn (by positivity) atom (Or.inr room) hX
    (capQ k (mem_insert_self _ _)) (capQ (k+1) (mem_insert_of_mem (mem_singleton_self _)))
  have mult (j : ℕ) {x y : ℝ} (le : x≤y) :
      (M:ℝ)*x/(j.factorial:ℝ) ≤ (M:ℝ)*y/(j.factorial:ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  have left := sub_le_sub_right (mult k pay) X
  have right := mul_le_mul_of_nonneg_left
    (add_le_add_right (mult (k+1) (pow_le_pow_left₀ μn hi (k+1))) X)
    (show 0≤(k+1:ℝ) by positivity)
  exact ⟨Q,sub,lo,hi,(sub_le_sub left right).trans estimate⟩

end
end Erdos708
