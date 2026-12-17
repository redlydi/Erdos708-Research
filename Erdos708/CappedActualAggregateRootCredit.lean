import Erdos708.CappedActualRootCredit

namespace Erdos708
open Finset
noncomputable section

/-- §7 low total rank: exact root credits with a general aggregate
common-root second moment, allowing short compatible intersections.
No relative lower bound for individual short intersections is assumed. -/
theorem capped_actual_aggregate_root_credit (M U s : ℕ) (T : Finset ℕ)
    (J : Finset (ℕ × (ℕ × ℕ))) (P : Finset (ℕ × ℕ))
    (F : ℕ × (ℕ × ℕ) → Finset (Finset (ℕ × ℕ)))
    (z : ℕ → ℝ) (σ θ c b₀ K : ℝ)
    (sp : 0 < σ) (tp : 0 < θ) (cp : 0 < c) (bn : 0 ≤ b₀) (Kn : 0≤K)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p)
    (pr : ∀ a ∈ P, a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2)
    (base : ∀ k ∈ J, 0 < k.1 ∧ k.2 ∈ P ∧
      (∀ p : ℕ, p.Prime → p ∣ k.1 → p ≤ U) ∧ θ ≤ cappedActualAtomPrice z k.2 ∧
      cappedActualLoad M z k.1 < 1)
    (fam : ∀ k ∈ J, ∀ D ∈ F k, D ⊆ P ∧ k.2 ∈ D ∧
      Set.InjOn Prod.fst (↑D : Set (ℕ × ℕ)) ∧
      1+σ ≤ cappedActualLoad M z (k.1*D.prod cappedActualAtomValue)) :
    let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let H := fun k : ℕ × (ℕ × ℕ) => (M:ℝ)/k.1*V
    let S := fun k => H k*∑ D ∈ F k, (1:ℝ)/(D.prod cappedActualAtomValue : ℕ)
    (∀ k ∈ J, (c*S k)^2 ≤
      (((F k).biUnion (fun D => cappedActualExactBank s M (k.1*D.prod cappedActualAtomValue) U)).card:ℝ)*
        (K*S k)) →
    (T.card:ℝ) ≤ b₀*(∑ k ∈ J, S k) →
    (T.card:ℝ) ≤
      (b₀*(K/c^2)*((1+σ)/σ)/θ)*
      (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
          max (cappedActualLoad M z b-1) 0) := by
  classical
  intro V H S second demand
  let B := fun k : ℕ × (ℕ × ℕ) => (F k).biUnion fun D =>
    cappedActualExactBank s M (k.1*D.prod cappedActualAtomValue) U
  let I := (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1)
  have Vn : 0 ≤ V := by
    apply prod_nonneg
    intro p pp
    have pr := (mem_filter.mp pp).2
    exact sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast pr.one_lt.le) (by positivity))
  have P' (a : ℕ × ℕ) (ap : a ∈ P) : a.1.Prime ∧ U < a.1 ∧ 0 < a.2 :=
    ⟨(mem_filter.mp (pr a ap).1).2,(pr a ap).2⟩
  have exactB (k : ℕ × (ℕ × ℕ)) (hk : k ∈ J) (b : ℕ) (hb : b ∈ B k) : slowActualProfile U b = k.1 ∧
      k.2.1 ∈ primesTo M ∧ 0 < k.2.2 ∧ b.factorization k.2.1 = k.2.2 := by
    obtain ⟨D,hd,bd⟩ := mem_biUnion.mp hb
    have q := pr k.2 (base k hk).2.1
    have e := capped_actual_exact_bank_profile_root D k.2 s M k.1 U b
      (base k hk).1 (base k hk).2.2.1
      (fun a ha => (P' a ((fam k hk D hd).1 ha)).1 |> fun pp =>
        ⟨pp,(P' a ((fam k hk D hd).1 ha)).2.1⟩)
      (fam k hk D hd).2.1 q.2.2 (fam k hk D hd).2.2.1 bd
    exact ⟨e.1,q.1,q.2.2,e.2⟩
  have BI : ∀ k ∈ J, B k ⊆ I := by
    intro k hk b hb
    have eq := (exactB k hk b hb).1
    obtain ⟨D,hd,bd⟩ := mem_biUnion.mp hb
    exact mem_filter.mpr ⟨(mem_filter.mp bd).1,by
      rw [eq]
      exact (base k hk).2.2.2.2⟩
  have overloaded (k : ℕ × (ℕ × ℕ)) (hk : k ∈ J) (b : ℕ) (hb : b ∈ B k) : 1+σ ≤ cappedActualLoad M z b := by
    obtain ⟨D,hd,bd⟩ := mem_biUnion.mp hb
    have bw := (mem_filter.mp bd).1
    have bp : 0 < b := by have := (mem_Ioc.mp bw).1; omega
    have dp : 0 < D.prod cappedActualAtomValue :=
      prod_pos (fun a ha => pow_pos (P' a ((fam k hk D hd).1 ha)).1.pos _)
    exact (fam k hk D hd).2.2.2.trans
      (capped_actual_load_mono_dvd M z price (Nat.mul_pos (base k hk).1 dp) bp (mem_filter.mp bd).2.1)
  have credit := capped_actual_exact_root_credit_budget M U I J B z σ θ sp tp price BI
    exactB (fun k hk => (base k hk).2.2.2.1) overloaded
  have count (k : ℕ × (ℕ × ℕ)) (hk : k ∈ J) : S k ≤ (K/c^2)*((B k).card:ℝ) := by
    have Sn : 0 ≤ S k := mul_nonneg (mul_nonneg (by positivity) Vn)
      (sum_nonneg (fun _ _ => by positivity))
    exact capped_actual_cancel_root_second_moment c (S k) _ K cp Sn
      (Nat.cast_nonneg _) Kn (second k hk)
  have sc := sum_le_sum count
  rw [← mul_sum] at sc
  let A := ∑ b ∈ I, max (cappedActualLoad M z b-1) 0
  have bound : (∑ k ∈ J, ((B k).card:ℝ)) ≤ (((1+σ)/σ)/θ)*A := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ tp).mpr (by simpa only [mul_comm] using credit)
  have zero : 0 ≤ K/c^2 := by positivity
  calc
    _ ≤ b₀ * ((K/c^2) * ∑ k ∈ J, ((B k).card:ℝ)) :=
      demand.trans (mul_le_mul_of_nonneg_left sc bn)
    _ ≤ b₀ * ((K/c^2) * ((((1+σ)/σ)/θ)*A)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bound zero) bn
    _ = _ := by unfold A; ring

end
end Erdos708
