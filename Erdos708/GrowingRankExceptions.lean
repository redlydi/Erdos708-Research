import Erdos708.GrowingRankCover
import Erdos708.ExceptionalRankCover

namespace Erdos708
open Finset Filter Real
open scoped Topology
noncomputable section

-- Positive-window portion of the already written proof of Theorem 1,
-- needed because the exception repair keeps the same chosen window.
private theorem growing_rank_positive :
    ∀ᶠ M : ℕ in atTop, ∀ (k : ℕ), (k:ℝ)≤(12/25:ℝ)*log (log (M:ℝ)) →
      ∀ (A : Finset ℕ), A.Nonempty →
      (∀ a∈A,2≤a ∧ a≤M ∧ a.primeFactorsList.length≤k) →
      ∀ s : ℕ, tau A (window s M)≤2*A.card-1 := by
  let z : ℝ := 9/25
  let c : ℝ := 12/25
  have zp : 0<z := by norm_num [z]
  have zl : z<1 := by norm_num [z]
  have crit : c*log (1+1/z)<1-z := growing_rank_constant_certificate
  classical
  filter_upwards [eventually_ge_atTop (64:ℕ),growing_rank_gcd_row_budget z c zp zl crit] with M hm row
  intro k hk A ne bounds
  obtain ⟨a₀,ha₀⟩ := ne
  have existsSplit (a : ℕ) :
      ∃ u v : ℕ, a∈A → a=u*v ∧
        ∀ h∈[u,v],∀ p,p.Prime→p∣h→h^2≤a*p := by
    by_cases ha : a∈A
    · obtain ⟨u,v,_,_,e,g⟩ := prime_factor_split a (bounds a ha).1
      exact ⟨u,v,fun _=>⟨e,g⟩⟩
    · exact ⟨1,1,fun h=>False.elim (ha h)⟩
  choose u v huv using existsSplit
  have split : ∀ a∈A,a=u a*v a := fun a ha=>(huv a ha).1
  have greedy : ∀ a∈A,∀ h∈[u a,v a],∀ p,p.Prime→p∣h→h^2≤a*p :=
    fun a ha=>(huv a ha).2
  intro s
  exact
    tau_le_gcd_budget_split A s M a₀ u v ha₀ hm
      (fun a ha=>⟨(bounds a ha).1,(bounds a ha).2.1⟩) split greedy
      (row k hk A a₀ u v bounds split greedy)

/-- Theorem 2 of growing-prime-factors, exact signed interval bound.
The finite condition 2Dm≤n is the eventual budget supplied by 2Dm=o(n). -/
theorem signedTau_le_growing_rank_exceptions :
    ∀ᶠ M : ℕ in atTop, ∀ (A G : Finset ℕ) (x : ℤ),
      G⊆A → G.Nonempty →
      (∀ a∈A,2≤a ∧ a≤M) →
      (∀ a∈G,(a.primeFactorsList.length:ℝ)≤(12/25:ℝ)*log (log (M:ℝ))) →
      3*A.card<M →
      2*exceptionalRankD M (3*A.card)*(A\G).card≤A.card →
      signedTau A (signedWindow x M)≤
        2*G.card-1+(2*exceptionalRankD M (3*A.card)-1)*(A\G).card := by
  classical
  filter_upwards [growing_rank_positive] with M positive
  intro A G x sub gne bounds rank large small
  let D := exceptionalRankD M (3*A.card)
  let k := Nat.floor ((12/25:ℝ)*log (log (M:ℝ)))
  obtain ⟨a,ha⟩ := gne
  have nn : 0≤(12/25:ℝ)*log (log (M:ℝ)) :=
    (Nat.cast_nonneg a.primeFactorsList.length).trans (rank a ha)
  have kr : (k:ℝ)≤(12/25:ℝ)*log (log (M:ℝ)) := Nat.floor_le nn
  have gr : ∀ a∈G,2≤a ∧ a≤M ∧ a.primeFactorsList.length≤k := by
    intro b hb
    refine ⟨(bounds b (sub hb)).1,(bounds b (sub hb)).2,?_⟩
    by_cases h : b.primeFactorsList.length=0
    · simp [h]
    · exact (Nat.le_floor_iff' h).mpr (rank b hb)
  have gc := card_pos.mpr gne
  have le := card_le_card sub
  have room : 2*G.card-1+(2*D-1)*(A\G).card≤3*A.card := by
    have h := Nat.mul_le_mul_right (A\G).card (Nat.sub_le (2*D) 1)
    change 2*D*(A\G).card≤A.card at small
    omega
  exact signedTau_le_of_positive_windows A M
    (fun a ha=>⟨by have := (bounds a ha).1; omega,(bounds a ha).2⟩)
    (2*G.card-1+(2*D-1)*(A\G).card) (by omega)
    (fun s=>tau_le_exceptional_rank_ceiling A G M s sub gne
      (fun a ha=>⟨by have := (bounds a ha).1; omega,(bounds a ha).2⟩)
      (positive k kr G gne gr s) large room) x

end
end Erdos708
