import Erdos708.JointStickInfiniteLimit

namespace Erdos708
open Finset Filter MeasureTheory
open scoped Topology
noncomputable section

/-- A test supported on a finite subfamily can be summed using the
ordered injections into that subfamily, without depending on its order. -/
theorem joint_finite_embedding_test_restrict {A B : Type*} [Fintype A] [Fintype B]
    (j : ℕ) (e : B ↪ A) (f : (Fin j → A) → ℝ)
    (support : ∀ q : Fin j ↪ A, (∃ i, q i ∉ Set.range e) → f q=0) :
    (∑ q : Fin j ↪ A, f q) = ∑ q : Fin j ↪ B, f (fun i => e (q i)) := by
  classical
  let E : (Fin j ↪ B) ↪ (Fin j ↪ A) :=
    ⟨fun q => q.trans e, fun q r h => by
      ext i
      exact e.injective (congrArg (fun z : Fin j ↪ A => z i) h)⟩
  rw [← sum_subset (subset_univ (univ.map E)) (f := fun q : Fin j ↪ A => f q)]
  · rw [sum_map]; rfl
  · intro q _ hn
    apply support q
    by_contra! h
    let r : Fin j ↪ B := ⟨fun i => Classical.choose (h i), fun i k he => q.injective (by
      have ei := Classical.choose_spec (h i)
      have ek := Classical.choose_spec (h k)
      exact ei.symm.trans ((congrArg e he).trans ek))⟩
    apply hn
    refine mem_map.mpr ⟨r,mem_univ _,?_⟩
    ext i
    exact Classical.choose_spec (h i)

/-- The infinite stick factorial test equals the finite chart test
when that chart enumerates exactly the pieces at least the fixed cutoff. -/
theorem joint_stick_infinite_test_eq_selected {B : Type*} [Fintype B]
    (j : ℕ) (t c : ℝ) (u : ℕ → ℝ) (tn : 0≤t) (cp : 0<c)
    (un : ∀ i, 0≤u i ∧ u i≤1) (e : B ↪ ℕ)
    (selected : ∀ i, i ∈ Set.range e ↔ c≤jointStickPart t u i)
    (f : (Fin j → ℝ) → ℝ)
    (support : ∀ x : Fin j → ℝ, (∃ i, x i<c) → f x=0) :
    jointStickInfiniteTest j t u f =
      ∑ q : Fin j ↪ B, f (fun i => jointStickPart t u (e (q i))) := by
  obtain ⟨N,hN⟩ := joint_stick_big_eventually_in_prefix t c u tn cp un
  let lift : B ↪ Fin N :=
    ⟨fun b => ⟨e b, hN _ ((selected _).mp ⟨b,rfl⟩)⟩,
      fun a b h => e.injective (congrArg Fin.val h)⟩
  have hn : jointStickPrefixTest j N t u f =
      ∑ q : Fin j ↪ B, f (fun i => jointStickPart t u (e (q i))) := by
    change (∑ q : Fin j ↪ Fin N, f (fun i => jointStickPart t u (q i))) = _
    refine joint_finite_embedding_test_restrict j lift (fun q => f (fun i => jointStickPart t u (q i))) ?_
    intro q hq
    obtain ⟨i,hi⟩ := hq
    apply support
    refine ⟨i,lt_of_not_ge (fun ge => hi ?_)⟩
    obtain ⟨b,be⟩ := (selected (q i).val).mpr ge
    exact ⟨b,Fin.ext be⟩
  have eq : (fun n => jointStickPrefixTest j n t u f) =ᶠ[atTop]
      fun _ => jointStickPrefixTest j N t u f := by
    filter_upwards [eventually_ge_atTop N] with n hh
    exact joint_stick_prefix_test_stabilizes j N n t c u f hh support hN
  have h : Tendsto (fun n => jointStickPrefixTest j n t u f) atTop
      (𝓝 (jointStickPrefixTest j N t u f)) := tendsto_const_nhds.congr' eq.symm
  exact (h.limUnder_eq).trans hn

end
end Erdos708
