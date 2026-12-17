import Erdos708.CappedActualSaturated
namespace Erdos708
open Finset
noncomputable section

/-- Finite error in the original full-atom exact-bank comparison. -/
def cappedActualSaturatedBankError (M U k : ℕ) (ell : ℝ) : ℝ :=
  let H := (M:ℝ)/k
  let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
  let α := 5*Real.exp (9/10)*Real.exp (-90*ell)
  let Q := k.primeFactors \ primesTo U
  2*α*(H*V)+(H+1)*(∑ p ∈ Q, 1/(p:ℝ))+(Q.card:ℝ)

/-- The finite single-profile instance of (9), now with the errors
supplied by the sieve for the actual h and h·p^j banks. -/
theorem capped_actual_saturated_profile_sieve_payment
    (A : Finset ℕ) (D : Finset (ℕ × ℕ)) (s M U h T : ℕ) (z : ℕ → ℝ) (ell : ℝ)
    (um : U ≤ M) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ)) (el : 21 ≤ ell)
    (hp : 0 < h) (smooth : ∀ p : ℕ, p.Prime → p ∣ h → p ≤ U)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p)
    (sat : 1 ≤ cappedActualLoad U z h)
    (source : A ⊆ cappedActualExactBank 0 M h U)
    (sourceProfile : ∀ b ∈ A, cappedAdaptiveSmoothPart U b = h ∧ b/h ≤ T*T)
    (all : ∀ b ∈ A, ∀ u ∈ cappedActualExternalAtoms M U b, cappedActualAtomValue u ≤ T → u ∈ D)
    (labels : ∀ u ∈ D, u.1 ∈ primesTo M ∧ 0 < u.2 ∧ U < u.1)
    (baseLength : Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/h)
    (atomLength : ∀ u ∈ D,
      Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/(h*cappedActualAtomValue u : ℕ)) :
    (∑ b ∈ A, cappedActualLoad M z b) -
      (∑ b ∈ cappedActualExactBank s M h U, max (cappedActualLoad M z b-1) 0) ≤
      2*A.card + cappedActualSaturatedBankError M U h ell * (cappedActualLoad U z h-1) +
        ∑ u ∈ D, cappedActualSaturatedBankError M U (h*cappedActualAtomValue u) ell *
          cappedActualAtomPrice z u := by
  classical
  have cmp (S : Finset ℕ) (k : ℕ) (kp : 0 < k)
      (length : Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/k)
      (sub : S ⊆ cappedActualExactBank 0 M k U) :
      (S.card:ℝ) ≤ ((cappedActualExactBank s M k U).card:ℝ) +
        cappedActualSaturatedBankError M U k ell := by
    have q := capped_actual_source_bank_comparison S s M k U ell kp hu vl el length
      (fun a ha => (mem_filter.mp (sub ha)).1) (fun a ha => (mem_filter.mp (sub ha)).2)
    dsimp only [cappedActualSaturatedBankError] at *
    linarith only [q]
  refine capped_actual_saturated_profile_payment A (cappedActualExactBank s M h U)
    D M U h T z um price sat ?_ ?_ all (fun u hu => (labels u hu).1)
    (cappedActualSaturatedBankError M U h ell)
    (fun u => cappedActualSaturatedBankError M U (h*cappedActualAtomValue u) ell)
    (cmp A h hp baseLength source) ?_
  · intro b hb
    obtain ⟨bw,_,_,clean⟩ := mem_filter.mp (source hb)
    obtain ⟨hs,hsize⟩ := sourceProfile b hb
    exact ⟨(mem_Ioc.mp bw).1,hs,clean,hsize⟩
  · intro b hb
    obtain ⟨bw,hd,_,clean⟩ := mem_filter.mp hb
    exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp bw).1,hd,clean⟩
  · intro u hm
    obtain ⟨pM,he,hu⟩ := labels u hm
    have vp : 0 < cappedActualAtomValue u := pow_pos (mem_filter.mp pM).2.pos _
    rw [← capped_actual_exact_full_atom_eq s M h U u hp pM he hu smooth]
    apply cmp _ _ (Nat.mul_pos hp vp) (atomLength u hm)
    rw [capped_actual_exact_full_atom_eq 0 M h U u hp pM he hu smooth]
    intro b hb
    exact mem_filter.mpr ⟨source (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
end
end Erdos708
