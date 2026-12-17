import Erdos708.AnalyticFiniteInputs
import Erdos708.SlowParameterBudgets

namespace Erdos708
open Finset Filter
noncomputable section

set_option maxHeartbeats 2000000 in
/-- Uniform application of the finite second-maximum bound at the actual
density parameters of §4 (6). The exceptional set is independent of the
tested tuple, and repeated primes are allowed. -/
theorem slow_eventual_regular_second_maximum (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ t : ℝ in Filter.atTop, ∀ (s M : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → 2*A.card ≤ M → A.Nonempty →
      t = Real.log ((M:ℝ)/A.card) → t ≤ 2*Real.log (Real.log M) →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      0 ≤ objective A (window s M) (cappedLoad (primesTo M)
        (fun p j => min (z p * (j:ℝ)) 1)) →
      let B := 1+t
      let x := Real.log B
      let κ := 1/x^2
      let k := ⌈2*x^2⌉₊
      let U := Real.exp (Real.log M/B^3)
      let P₀ := Real.exp (Real.log M*κ/4)
      let lam := 1/B
      let a := Real.exp (-t/(4*(k:ℝ)))
      let S := (primesTo M).filter (fun p : ℕ => U < (p:ℝ) ∧ κ < z p)
      ∃ E ⊆ S, reciprocalMass E < 2*a+(⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀) ∧
        reciprocalMass E ≤ ε ∧
        ∀ (p r : ℕ) (J : List ℕ), p ∈ S \ E →
          (∀ q ∈ J, q ∈ S \ E ∧ q ≤ r) → p*J.prod*r ≤ M →
          z p + (J.map z).sum ≤ 1+2*((k:ℝ)+1)*κ^2 ∧
          z p + (J.map z).sum ≤ 1+ε := by
  classical
  obtain ⟨X,hX⟩ := eventually_atTop.mp
    (slow_eventual_parameter_budgets.and
      (slow_eventual_parameter_limits ε 1 ep zero_le_one))
  filter_upwards [eventually_ge_atTop (Real.exp (max X 10))] with t ht
  intro s M A z bank half ne htdef range price good B x κ k U P₀ lam a S
  have tp : 0 < t := (Real.exp_pos _).trans_le ht
  have Bp : 0 < B := by change 0 < 1+t; linarith
  have hb : Real.exp x = B := Real.exp_log Bp
  have htEq : Real.exp x-1 = t := by rw [hb]; dsimp [B]; ring
  have xbound : max X 10 ≤ x := by
    apply Real.exp_le_exp.mp
    rw [hb]
    change Real.exp (max X 10) ≤ 1+t
    linarith only [ht]
  have hx : X ≤ x := (le_max_left _ _).trans xbound
  have x10 : 10 ≤ x := (le_max_right _ _).trans xbound
  have xp : 0 < x := by linarith only [x10]
  have npos : 0 < A.card := Finset.card_pos.mpr ne
  have mp : 0 < M := by omega
  have mR : 0 < (M:ℝ) := by exact_mod_cast mp
  have nR : 0 < (A.card:ℝ) := by exact_mod_cast npos
  have m1 : 1 < (M:ℝ) := by exact_mod_cast (show 1 < M by omega)
  let L := Real.log (M:ℝ)
  have Lp : 0 < L := Real.log_pos m1
  have ML : Real.exp L = (M:ℝ) := Real.exp_log mR
  have nL : (M:ℝ)*Real.exp (-t) = (A.card:ℝ) := by
    rw [Real.exp_neg, htdef, Real.exp_log (div_pos mR nR)]
    field_simp [mR.ne',nR.ne'] <;> ring
  have hr : Real.exp x-1 ≤ 2*Real.log L := by rw [htEq]; exact range
  obtain ⟨budget,limits⟩ := hX x hx
  have b := budget L Lp hr
  have lim := limits L Lp hr
  dsimp only at b lim
  rw [htEq,hb,ML,nL] at b
  rw [htEq,hb] at lim
  obtain ⟨high,room,tail,cost,sparse,loss,unit,scale,small,_⟩ := b
  obtain ⟨_,_,cutoff,_,_,_,rareLimit,errorLimit⟩ := lim
  have cost' : (k.factorial:ℝ)*((A.card:ℝ)*(Real.exp 1*8+Real.log ((M:ℝ)/A.card))) +
      P₀^k+P₀^(k+1) < (M:ℝ)*a^k/2 := by
    rw [← htdef]
    exact cost
  obtain ⟨E,es,rare,bound⟩ := slow_regular_second_maximum s M k A z U P₀ κ a lam
    mp (Real.exp_pos _) (Real.exp_pos _) (by positivity) (Real.exp_pos _)
    (by positivity) price bank half ne high room tail cost' sparse loss unit scale small good
  refine ⟨E,es,rare,rare.le.trans rareLimit,?_⟩
  have Ularge : 4 < U := by
    have htx : x ≤ t := by
      have h := Real.add_one_le_exp x
      rw [hb] at h
      change x+1 ≤ 1+t at h
      linarith only [h]
    have hD : 5 ≤ Real.log L := by
      change t ≤ 2*Real.log L at range
      linarith only [range,htx,x10]
    have hV : 5 ≤ L/B^3 := by
      have hh : Real.log L ≤ L/B^3 := by simpa only [one_mul] using cutoff
      exact hD.trans hh
    change 4 < Real.exp (L/B^3)
    have h := Real.add_one_le_exp (L/B^3)
    linarith only [h,hV]
  intro p r J root src fits
  have h : z p + (J.map z).sum ≤ 1+2*((k:ℝ)+1)*κ^2 := by
    by_cases large : 4 ≤ r
    · exact bound p r J root src large fits
    · cases J with
      | nil =>
        have pp : p ∈ primesTo M := (mem_filter.mp (mem_sdiff.mp root).1).1
        simp only [List.map_nil,List.sum_nil,add_zero]
        exact (price p pp).2.trans (le_add_of_nonneg_right (by positivity))
      | cons q J =>
        have qin := src q (by simp)
        have qu : U < (q:ℝ) := (mem_filter.mp (mem_sdiff.mp qin.1).1).2.1
        have qr : (q:ℝ) ≤ r := by exact_mod_cast qin.2
        have rr : 4 ≤ (r:ℝ) := (Ularge.trans (qu.trans_le qr)).le
        exact (large (by exact_mod_cast rr)).elim
  exact ⟨h,h.trans (add_le_add_left errorLimit 1)⟩

end
end Erdos708
