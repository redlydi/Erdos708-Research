import Erdos708.SlowActualReserve
import Erdos708.SlowSecondMaximumAsymptotic

namespace Erdos708
open Finset Filter
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§4 (5)–(6). Use one actual rare set for both reciprocal mass bounds and
the second-maximum test. The integer and real cutoffs select the same
primes, so the same set applies to the source reserve.
-/

/-- §4: simultaneous actual pool masses and second maximum at the
floored small-prime cutoff used by the actual source profiles. -/
theorem slow_eventual_actual_prime_pools (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ (s M : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → 2*A.card ≤ M → A.Nonempty →
      Real.exp x-1 = Real.log ((M:ℝ)/A.card) →
      Real.exp x-1 ≤ 2*Real.log (Real.log M) →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      0 ≤ objective A (window s M) (slowActualLoad M z) →
      let L := Real.log (M:ℝ)
      let B := Real.exp x
      let U := ⌊Real.exp (L/B^3)⌋₊
      let Q := (primesTo M).filter (fun p => U < p)
      let P := Q.filter (fun p => 1/x^2 < z p)
      let κ := 1/x^2
      let k := ⌈2*x^2⌉₊
      let P₀ := Real.exp (L*κ/4)
      let η := 2*Real.exp (-(B-1)/(4*(k:ℝ)))+
        (⌊1/κ^2⌋₊+1 : ℕ)*(1/B+1/P₀)
      ∃ E ⊆ P, reciprocalMass E < η ∧ reciprocalMass E ≤ ε ∧
        reciprocalMass Q ≤ (9/2)*x ∧
        reciprocalMass P ≤ 1+3*(1+Real.log x) ∧
        (∀ p ∈ P\E, P₀ < (p:ℝ)) ∧
        ∀ (p r : ℕ) (J : List ℕ), p ∈ P\E →
          (∀ q ∈ J, q ∈ P\E ∧ q ≤ r) → 4 ≤ r → p*J.prod*r ≤ M →
          z p+(J.map z).sum ≤ 1+ε := by
  classical
  filter_upwards [slow_eventual_parameter_budgets,
    slow_eventual_parameter_limits ε 20000 ep (by norm_num),
    eventually_ge_atTop (21:ℝ)] with x budgets limits x21
  intro s M A z src half ne deficit range price good L B U Q P κ k P₀ η
  have xp : 0 < x := by linarith only [x21]
  have x1 : 1 ≤ x := by linarith only [x21]
  have mp : 0 < M := by have np := Finset.card_pos.mpr ne; omega
  have m1 : 1 < (M:ℝ) := by
    have np := Finset.card_pos.mpr ne
    exact_mod_cast (show 1 < M by omega)
  have Lp : 0 < L := Real.log_pos m1
  have b := budgets L Lp range
  have lim := limits L Lp range
  dsimp only at b lim
  obtain ⟨high,room,tail,cost,sparse,loss,unit,scale,small,Hfit⟩ := b
  obtain ⟨_,_,cutoff,_,_,_,rareLimit,errorLimit⟩ := lim
  have logL : 1 ≤ Real.log L := by
    have grow := Real.add_one_le_exp x
    change Real.exp x-1 ≤ 2*Real.log L at range
    linarith only [grow,range,x21]
  have Vbig : 10000 ≤ L/B^3 := by
    have lower := mul_le_mul_of_nonneg_left logL (by norm_num : (0:ℝ) ≤ 20000)
    linarith only [cutoff,lower]
  have v₀ : 10000 ≤ L/(4*x^2) := by
    have ordered := Real.exp_lt_exp.mp Hfit
    have norm : L*(1/x^2)/4 = L/(4*x^2) := by ring
    rw [norm] at ordered
    have grow : L/B^3 ≤ 200*x*(L/B^3) := by
      nlinarith only [Vbig,x21]
    exact Vbig.trans (grow.trans ordered.le)
  have cost' : (k.factorial:ℝ)*((A.card:ℝ)*
      (Real.exp 1*8+Real.log ((M:ℝ)/A.card)))+P₀^k+P₀^(k+1) <
        (M:ℝ)*(Real.exp (-(B-1)/(4*(k:ℝ))))^k/2 := by
    have Mr : 0 < (M:ℝ) := by exact_mod_cast mp
    have nr : 0 < (A.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ne
    have count : (M:ℝ)*Real.exp (-(B-1)) = (A.card:ℝ) := by
      rw [deficit,Real.exp_neg,Real.exp_log (div_pos Mr nr)]
      field_simp [Mr.ne',nr.ne']
    rw [← deficit]
    rw [Real.exp_log Mr,count] at cost
    exact cost
  obtain ⟨E,es,rare,regular,second⟩ := slow_regular_second_maximum_with_cutoff
    s M k A z (Real.exp (L/B^3)) P₀ κ
    (Real.exp (-(B-1)/(4*(k:ℝ)))) (1/B)
    mp (Real.exp_pos _) (Real.exp_pos _) (by dsimp [κ]; positivity)
    (Real.exp_pos _) (by dsimp [B]; positivity)
    price src half ne high room tail cost' sparse loss unit scale small good
  have eqQ : Q = (primesTo M).filter (fun p : ℕ => Real.exp (L/B^3) < (p:ℝ)) := by
    ext p
    simp only [Q,mem_filter]
    exact and_congr_right fun _ => (Nat.floor_lt (Real.exp_pos _).le)
  have eqP : P = (primesTo M).filter
      (fun p : ℕ => Real.exp (L/B^3) < (p:ℝ) ∧ κ < z p) := by
    rw [show P = Q.filter (fun p => κ < z p) from rfl,eqQ]
    ext p
    simp only [mem_filter]
    tauto
  have es' : E ⊆ P := by rw [eqP]; exact es
  have regular' : ∀ p ∈ P\E, P₀ < (p:ℝ) := by rw [eqP]; exact regular
  have masses := slow_actual_prime_pool_masses M x z E x1 Vbig v₀
  have pzero : Real.exp (L/(4*x^2)) = P₀ := by congr 1; dsimp [κ]; ring
  dsimp only at masses
  rw [← eqQ,← eqP,pzero] at masses
  have rareOne : reciprocalMass E ≤ 1 :=
    (rare.le.trans sparse).trans (by norm_num)
  have mass := masses es' rareOne regular'
  refine ⟨E,es',rare,rare.le.trans rareLimit,mass.1,mass.2,regular',?_⟩
  intro p r J pg js rl fits
  have sec := second p r J (by rw [← eqP]; exact pg)
    (by intro q qj; have h := js q qj; rw [eqP] at h; exact h) rl fits
  exact sec.trans (add_le_add_left errorLimit 1)

end
end Erdos708
