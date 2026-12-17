import Erdos708.CappedActualAtoms
import Erdos708.ShortSieveCompletion
import Erdos708.RemainingFiniteTransfer

namespace Erdos708
open Finset
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-capped-prime-power-atoms.md`,
§4 (6),(7), and the exact h,d banks in §§5,6,9.

Apply the checked quotient identity and finite sieve to the actual bank.
The cost below instantiates the extra-base exclusion in (7). The finite
quotient window has length at most H+1, so its rounded exclusion cost
uses H+1 in place of H; this is retained explicitly. No probability
model for source multiplicities is assumed.

Remaining source applications for the original capped upper strip:
* §3 (4),(5): adaptive parameter limits, full-price high-Omega deletion,
  and the two-branch Rankin bound for h > M^(4/5), including t ≤ .30 log M.
* §4 (8), lines 103–111: rare prime-power marker exclusions for long and
  short quotients, with all markers coprime to the divided divisor.
* §5 (9)–(12): saturated-profile summation, small significant first-power
  pool contradiction, rare/regular price bands, and the regular group bound.
* §6 (13),(14): compatible full-atom reciprocal-lcm sum, actual bank
  intersections and the complete common-root source-family application.
* §§7–8: the three full-rank exclusions, aggregate short intersections,
  insignificant reserve, and both rare-factor exclusions.
* §9, lines 211–234: construct the three actual source classes and their
  exact first-rare banks, derive their capacities, and sum their disjoint
  resources with the saturated profiles and the discarded full prices.
* Then specialize the preceding capped comparison to
  2 log log M < t ≤ 2 log log M+C0 for every fixed positive C0.

No eventual capped estimate, integer endpoint, or resolution of either
open research problem is asserted here. All new candidates await
parent-owned CI compilation and foundational audit.
-/

/-- Exact full profile and full external atoms in the divided label k. -/
def cappedActualExactBank (s M k U : ℕ) : Finset ℕ :=
  (window s M).filter (fun b => k ∣ b ∧ k.Coprime (b/k) ∧
    ∀ p ∈ primesTo U, ¬p ∣ b/k)

/-- §§4,6,9: a root in the divided label has its exact full valuation
throughout this bank, with no bound on the other target valuations. -/
theorem capped_actual_exact_bank_valuation (s M k U b p : ℕ)
    (kp : 0 < k) (pp : p.Prime) (pk : p ∣ k)
    (hb : b ∈ cappedActualExactBank s M k U) :
    b.factorization p = k.factorization p := by
  obtain ⟨bw,kb,cop,clean⟩ := mem_filter.mp hb
  have bp : 0 < b := by have := (mem_Ioc.mp bw).1; omega
  have quotient : b/k ≠ 0 := by
    intro zero
    have eq := Nat.div_mul_cancel kb
    rw [zero,zero_mul] at eq
    exact bp.ne' eq.symm
  have absent : ¬p ∣ b/k := pp.coprime_iff_not_dvd.mp (cop.of_dvd_left pk)
  have zero : (b/k).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd absent
  have eq := Nat.factorization_mul quotient kp.ne'
  rw [Nat.div_mul_cancel kb] at eq
  rw [eq,Finsupp.add_apply,zero,zero_add]

private theorem capped_actual_rough_quotient (s M k U : ℕ) (ell : ℝ)
    (kp : 0 < k) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell)
    (length : Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/k) :
    let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let R := siftRows (Ioc (s/k) ((s+M)/k)) (primesTo U)
    |(R.card:ℝ)-(M:ℝ)/k*V| ≤
      5*Real.exp (9/10)*Real.exp (-90*ell)*((M:ℝ)/k*V) := by
  have kr : (0:ℝ) < k := Nat.cast_pos.mpr kp
  have fl (x : ℕ) : ⌊(x:ℝ)/k⌋₊ = x/k := by
    apply le_antisymm
    · apply (Nat.le_div_iff_mul_le kp).mpr
      have bound := (le_div_iff₀ kr).mp
        (Nat.floor_le (show 0 ≤ (x:ℝ)/k by positivity))
      exact_mod_cast bound
    · apply Nat.le_floor
      apply (le_div_iff₀ kr).mpr
      exact_mod_cast Nat.div_mul_le_self x k
  have estimate := slow_sieve_real_window U ((s:ℝ)/k) ((M:ℝ)/k) ell
    hu vl el (by positivity) length
  dsimp only at estimate ⊢
  rw [← add_div,← Nat.cast_add,fl,fl] at estimate
  exact estimate

/-- §4 (6),(7): uniform finite bounds for an actual exact-atom bank.
Only the distinct external bases of k are excluded in addition to the
small primes. Target atom values need not be bounded by M. -/
theorem capped_actual_exact_bank_bounds (s M k U : ℕ) (ell : ℝ)
    (kp : 0 < k) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell)
    (length : Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/k) :
    let H := (M:ℝ)/k
    let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let α := 5*Real.exp (9/10)*Real.exp (-90*ell)
    let Q := k.primeFactors\primesTo U
    let cost := (H+1)*(∑ p ∈ Q, 1/(p:ℝ))+(Q.card:ℝ)
    (1-α)*(H*V)-cost ≤ ((cappedActualExactBank s M k U).card:ℝ) ∧
      ((cappedActualExactBank s M k U).card:ℝ) ≤ (1+α)*(H*V) := by
  classical
  intro H V α Q cost
  let K := Ioc (s/k) ((s+M)/k)
  let R := siftRows K (primesTo U)
  let T := R.filter (fun b => ∀ p ∈ Q, ¬p ∣ b)
  have exactCount : (cappedActualExactBank s M k U).card = T.card := by
    rw [cappedActualExactBank,atom_exact_quotient_bank s M k (primesTo U) kp]
    congr 1
    ext b
    constructor
    · intro hb
      obtain ⟨bw,clean⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨bw,fun p pp =>
        clean p (mem_union_right _ pp)⟩,fun p pp =>
          clean p (mem_union_left _ (mem_sdiff.mp pp).1)⟩
    · intro hb
      obtain ⟨raw,extra⟩ := mem_filter.mp hb
      obtain ⟨bw,clean⟩ := mem_filter.mp raw
      refine mem_filter.mpr ⟨bw,?_⟩
      intro p pp
      rcases mem_union.mp pp with pk|pu
      · by_cases pu : p ∈ primesTo U
        · exact clean p pu
        · exact extra p (mem_sdiff.mpr ⟨pk,pu⟩)
      · exact clean p pu
  have order : s/k ≤ (s+M)/k := Nat.div_le_div_right (Nat.le_add_right s M)
  let W := (s+M)/k-s/k
  have windowEq : window (s/k) W = K := by
    dsimp only [window,W,K]
    rw [Nat.add_sub_of_le order]
  have width : (W:ℝ) ≤ H+1 := by
    have kr : (0:ℝ) < k := Nat.cast_pos.mpr kp
    have low : (s:ℝ)/k < (s/k:ℕ)+1 := by
      apply (div_lt_iff₀ kr).mpr
      have bound : s < (s/k+1)*k := by
        simpa only [Nat.mul_comm] using Nat.lt_mul_div_succ s kp
      exact_mod_cast bound
    have high : (((s+M)/k:ℕ):ℝ) ≤ ((s:ℝ)+(M:ℝ))/k := by
      apply (le_div_iff₀ kr).mpr
      exact_mod_cast Nat.div_mul_le_self (s+M) k
    have cast : (W:ℝ)=(((s+M)/k:ℕ):ℝ)-(s/k:ℕ) := Nat.cast_sub order
    rw [add_div] at high
    dsimp only [H]
    rw [cast]
    linarith only [low,high]
  have inside : R ⊆ window (s/k) W := by
    rw [windowEq]
    exact filter_subset _ _
  have exclusion := atom_exact_exclusion_cost (s/k) W R Q inside
    (fun p pp => (Nat.prime_of_mem_primeFactors (mem_sdiff.mp pp).1).pos)
  have loss : (R.card:ℝ)-(T.card:ℝ) ≤ cost := by
    refine exclusion.trans ?_
    exact add_le_add_right (mul_le_mul_of_nonneg_right width
      (sum_nonneg (fun _ _ => by positivity))) _
  have raw := capped_actual_rough_quotient s M k U ell kp hu vl el length
  change |(R.card:ℝ)-H*V| ≤ α*(H*V) at raw
  have upper : (T.card:ℝ) ≤ R.card := Nat.cast_le.mpr (card_le_card (filter_subset _ _))
  rw [exactCount]
  constructor
  · linarith only [(abs_le.mp raw).1,loss]
  · linarith only [(abs_le.mp raw).2,upper]

/-- §§5,9: compare the full actual source multiplicity to the exact
target bank, keeping the finite extra-base loss explicit. -/
theorem capped_actual_source_bank_comparison
    (A : Finset ℕ) (s M k U : ℕ) (ell : ℝ)
    (kp : 0 < k) (hu : 2 ≤ U) (vl : 20 ≤ Real.log (U:ℝ))
    (el : 21 ≤ ell)
    (length : Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/k)
    (src : A ⊆ window 0 M)
    (assigned : ∀ a ∈ A, k ∣ a ∧ k.Coprime (a/k) ∧
      ∀ p ∈ primesTo U, ¬p ∣ a/k) :
    let H := (M:ℝ)/k
    let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let α := 5*Real.exp (9/10)*Real.exp (-90*ell)
    let Q := k.primeFactors\primesTo U
    (A.card:ℝ) ≤ ((cappedActualExactBank s M k U).card:ℝ) +
      2*α*(H*V)+(H+1)*(∑ p ∈ Q, 1/(p:ℝ))+(Q.card:ℝ) := by
  intro H V α Q
  have subset : A ⊆ cappedActualExactBank 0 M k U := by
    intro a ha
    exact mem_filter.mpr ⟨src ha,assigned a ha⟩
  have source := capped_actual_exact_bank_bounds 0 M k U ell kp hu vl el length
  have target := capped_actual_exact_bank_bounds s M k U ell kp hu vl el length
  have count := (Nat.cast_le.mpr (card_le_card subset)).trans source.2
  change (A.card:ℝ) ≤ (1+α)*(H*V) at count
  have lower := target.1
  change (1-α)*(H*V)-((H+1)*(∑ p ∈ Q, 1/(p:ℝ))+(Q.card:ℝ)) ≤ _ at lower
  linarith only [count,lower]

/-- Predecessor §4 (8), long quotient: a forbidden full prime power
coprime to the divided label costs at most its reciprocal times a
constant multiple of the reference bank mass. -/
theorem capped_actual_forbidden_long_power (s M k U p j : ℕ)
    (kp : 0 < k) (pp : p.Prime) (up : U < p) (cop : k.Coprime (p^j))
    (hu : 2 ≤ U) (len : (U:ℝ) ≤ (M:ℝ)/↑(k*p^j)) :
    let V := ∏ r ∈ primesTo U, (1-1/(r:ℝ))
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    (((cappedActualExactBank s M k U).filter (fun b => p^j ∣ b)).card:ℝ) ≤
      72*C*((M:ℝ)/k*V)*(1/((p^j:ℕ):ℝ)) := by
  intro V C
  let q := p^j
  have qp : 0 < q := pow_pos pp.pos _
  have Kp : 0 < k*q := Nat.mul_pos kp qp
  have Kreal : (0:ℝ) < ↑(k*q) := by exact_mod_cast Kp
  have free : ∀ r ∈ primesTo U, ¬r ∣ q := by
    intro r hr h
    obtain ⟨hl,pr⟩ := mem_filter.mp hr
    have le : r ≤ U := Nat.le_of_lt_succ (mem_range.mp hl)
    have dv : r ∣ p := pr.dvd_of_dvd_pow h
    have eq := (Nat.prime_dvd_prime_iff_eq pr pp).mp dv
    omega
  let X := (window s M).filter (fun b => k*q ∣ b ∧ ∀ r ∈ primesTo U, ¬r ∣ b/k)
  have sub : (cappedActualExactBank s M k U).filter (fun b => q ∣ b) ⊆ X := by
    intro b hb
    obtain ⟨hbank,qb⟩ := mem_filter.mp hb
    obtain ⟨bw,kb,_,clean⟩ := mem_filter.mp hbank
    exact mem_filter.mpr ⟨bw,cop.mul_dvd_of_dvd_of_dvd kb qb,clean⟩
  have fl (x : ℕ) : ⌊(x:ℝ)/↑(k*q)⌋₊ = x/(k*q) := by
    apply le_antisymm
    · apply (Nat.le_div_iff_mul_le Kp).mpr
      have b := (le_div_iff₀ Kreal).mp (Nat.floor_le
        (show 0 ≤ (x:ℝ)/↑(k*q) by positivity))
      exact_mod_cast b
    · apply Nat.le_floor
      apply (le_div_iff₀ Kreal).mpr
      exact_mod_cast Nat.div_mul_le_self x (k*q)
  have hu' : (2:ℝ) ≤ U := by exact_mod_cast hu
  have count := selberg_real_short_window ((s:ℝ)/↑(k*q)) ((M:ℝ)/↑(k*q))
    U (by positivity) hu' len (primesTo U) (fun r rp rl =>
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp rl)),rp⟩)
  rw [← add_div,← Nat.cast_add,fl,fl] at count
  have card : (X.card:ℝ) ≤ 72*((M:ℝ)/↑(k*q))/Real.log U := by
    unfold X
    rw [anchor_exact_profile_quotient s M k q (primesTo U) kp qp
      (fun r hr => (mem_filter.mp hr).2) free]
    exact count
  refine (Nat.cast_le.mpr (card_le_card sub)).trans (card.trans ?_)
  have mert : 1/Real.log (U:ℝ) ≤ C*V := prime_mertens_product_lower U hu
  convert mul_le_mul_of_nonneg_left mert (show 0 ≤ 72*((M:ℝ)/↑(k*q)) by positivity) using 1
  · ring
  · rw [Nat.cast_mul]
    ring

end
end Erdos708
