import Erdos708.WeakDual
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace Erdos708
open Finset

/-- On common prices and a common target, only the omitted source
entries can increase the objective. -/
theorem objective_le_objective_add_deleted {β : Type*} [DecidableEq β]
    (A B I : Finset β) (X : β → ℝ) (nonneg : ∀ b ∈ B, 0 ≤ X b) :
    objective A I X ≤ objective B I X + ∑ a ∈ A \ B, X a := by
  have part := sum_sdiff (f := X) (inter_subset_left : A ∩ B ⊆ A)
  have missing : A \ (A ∩ B) = A \ B := by
    ext a
    simp only [mem_sdiff,mem_inter]
    tauto
  rw [missing] at part
  have order : (∑ a ∈ A ∩ B, X a) ≤ ∑ b ∈ B, X b :=
    sum_le_sum_of_subset_of_nonneg inter_subset_right (fun b hb _ => nonneg b hb)
  unfold objective
  linarith only [part,order]

/-- The two scaled valuation moment inequalities bound the total price
mean once the error in the first moment is at most one. -/
theorem bounded_price_mean_of_moments (μ a : ℝ)
    (low : μ-2 ≤ a) (second : a^2 ≤ (μ^2+3*μ)/2) : μ ≤ 16 := by
  by_contra! large
  have nonneg : 0 ≤ μ-2 := by linarith
  have sq := (pow_le_pow_left₀ nonneg low 2).trans second
  have q : 0 ≤ (μ-16)*μ := mul_nonneg (by linarith) (by linarith)
  nlinarith only [sq,q,large]

/-- Jensen's inequality turns an exponential moment on a finite set into
a logarithmic bound on the aggregate load of its nonempty subset. -/
theorem deleted_load_le_log_moment {β : Type*} [DecidableEq β]
    (S V : Finset β) (sub : S ⊆ V) (ne : S.Nonempty)
    (X : β → ℝ) (θ C : ℝ) (pos : 0 < θ)
    (moment : (∑ b ∈ V, Real.exp (θ * X b)) ≤ C*V.card) :
    (∑ b ∈ S, X b) ≤ (S.card : ℝ)/θ * Real.log (C*V.card/S.card) := by
  let m : ℝ := S.card
  have mp : 0 < m := by dsimp [m]; exact_mod_cast card_pos.mpr ne
  have jensen := ConvexOn.map_sum_le (t := S) convexOn_exp
    (w := fun _ => m⁻¹) (p := fun b => θ * X b)
    (fun _ _ => inv_nonneg.mpr mp.le)
    (by simp [m,nsmul_eq_mul,mp.ne'])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← mul_sum] at jensen
  have e : Real.exp (m⁻¹*(θ*∑ b ∈ S, X b)) ≤ C*(V.card : ℝ)/m := by
    rw [div_eq_inv_mul]
    exact jensen.trans (mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => (Real.exp_pos _).le)).trans moment)
      (inv_nonneg.mpr mp.le))
  have lp : 0 < C*(V.card : ℝ)/m := (Real.exp_pos _).trans_le e
  have logBound := (Real.le_log_iff_exp_le lp).mpr e
  change (∑ b ∈ S, X b) ≤ m/θ * Real.log (C*V.card/m)
  rw [mul_comm (m / θ), ← div_le_iff₀ (div_pos mp pos)]
  convert logBound using 1
  field_simp [mp.ne',pos.ne']; ring

/-- The moment argument for a nonnegative objective, expressed for
arbitrary loads on an unshifted bank and the target bank. -/
theorem half_density_moment_inequalities {β : Type*} [DecidableEq β]
    (A V I : Finset β) (X : β → ℝ) (μ E : ℝ) (sub : A ⊆ V) (ne : V.Nonempty)
    (size : I.card = V.card) (half : 2*A.card ≤ V.card)
    (dom : (∑ b ∈ V, X b) ≤ ∑ b ∈ I, X b)
    (good : 0 ≤ objective A I X)
    (mean : μ-E ≤ (∑ b ∈ V, X b)/(V.card : ℝ))
    (moment : (∑ b ∈ V, (X b)^2)/(V.card : ℝ) ≤ μ^2+3*μ) :
    let a := (∑ b ∈ A, X b)/(V.card : ℝ)
    μ-(E+1) ≤ a ∧ a^2 ≤ (μ^2+3*μ)/2 := by
  dsimp only
  let m : ℝ := V.card
  have mp : 0 < m := by dsimp [m]; exact_mod_cast card_pos.mpr ne
  have half' : 2*(A.card : ℝ) ≤ m := by dsimp [m]; exact_mod_cast half
  let a := (∑ b ∈ A, X b)/m
  have hinge : (∑ b ∈ I, X b) ≤ (I.card : ℝ) + ∑ b ∈ I, max (X b-1) 0 := by
    rw [show (I.card : ℝ) = ∑ _ ∈ I, (1 : ℝ) by simp, ← sum_add_distrib]
    exact sum_le_sum fun b _ => by have h := le_max_left (X b-1) (0 : ℝ); linarith
  have lower : μ-(E+1) ≤ a := by
    have part : (∑ b ∈ V, X b) ≤ m + ∑ b ∈ A, X b := by
      unfold objective at good
      rw [size] at hinge
      linarith only [dom, hinge, good]
    have h := (div_le_div_of_nonneg_right part mp.le)
    rw [add_div, div_self mp.ne'] at h
    change _ ≤ a
    change _ ≤ (∑ b ∈ V, X b)/m at mean
    linarith only [mean,h]
  have square : (∑ b ∈ A, X b)^2 ≤ (m/2) * ∑ b ∈ V, (X b)^2 := by
    have ca := sum_mul_sq_le_sq_mul_sq A X (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, sum_const, nsmul_eq_mul, mul_one] at ca
    rw [mul_comm] at ca
    refine ca.trans (mul_le_mul (by linarith only [half'])
      (sum_le_sum_of_subset_of_nonneg sub (fun b _ _ => sq_nonneg (X b))) (sum_nonneg fun b _ => sq_nonneg (X b))
      (by positivity))
  have second : a^2 ≤ (μ^2+3*μ)/2 := by
    dsimp [a]
    rw [div_pow]
    have h := div_le_div_of_nonneg_right square (sq_nonneg m)
    apply h.trans
    calc
      _ = ((∑ b ∈ V, X b^2)/m)/2 := by field_simp [mp.ne']; ring
      _ ≤ _ := div_le_div_of_nonneg_right moment (by norm_num)
  exact ⟨lower,second⟩

/-- The normalized moment bounds with floor error at most one. -/
theorem price_mean_le_of_half_density {β : Type*} [DecidableEq β]
    (A V I : Finset β) (X : β → ℝ) (μ : ℝ) (sub : A ⊆ V) (ne : V.Nonempty)
    (size : I.card = V.card) (half : 2*A.card ≤ V.card)
    (dom : (∑ b ∈ V, X b) ≤ ∑ b ∈ I, X b)
    (good : 0 ≤ objective A I X)
    (mean : μ-1 ≤ (∑ b ∈ V, X b)/(V.card : ℝ))
    (moment : (∑ b ∈ V, (X b)^2)/(V.card : ℝ) ≤ μ^2+3*μ) :
    μ ≤ 16 := by
  obtain ⟨lower,second⟩ := half_density_moment_inequalities A V I X μ 1 sub ne
    size half dom good mean moment
  exact bounded_price_mean_of_moments μ _ (by linarith only [lower]) second

/-- Every shifted bank has at least the total weighted valuation load
of the canonical bank. -/
theorem weighted_load_unshifted_le_shifted (M s : ℕ) (P : Finset ℕ) (w : ℕ → ℝ)
    (nonneg : ∀ p ∈ P, 0 ≤ w p) :
    let X := load P (fun b p => (b.factorization p : ℝ)) w
    (∑ b ∈ window 0 M, X b) ≤ ∑ b ∈ window s M, X b := by
  have pos (t b : ℕ) (hb : b ∈ window t M) : b ≠ 0 :=
    ((Nat.zero_le t).trans_lt (mem_Ioc.mp hb).1).ne'
  have cap (b : ℕ) (hb : b ∈ window 0 M) : b ≤ M := by
    simpa using (mem_Ioc.mp hb).2
  have cov := whole_window_covers s (fun b hb => ⟨Nat.pos_of_ne_zero (pos 0 b hb),cap b hb⟩)
  exact weighted_load_le_of_admissible _ _ P w (pos 0) (pos s)
    (admissible_of_covers (pos 0) (pos s) cap cov) nonneg

/-- At fixed prices, the exponential moment gives the stability
estimate in terms of the number of omitted entries. -/
theorem objective_stability_of_exponential_moment {β : Type*} [DecidableEq β]
    (A B V I : Finset β) (X : β → ℝ) (θ C : ℝ)
    (sub : A ⊆ V) (omitted : (A \ B).Nonempty)
    (nonneg : ∀ b ∈ B, 0 ≤ X b) (pos : 0 < θ)
    (moment : (∑ b ∈ V, Real.exp (θ * X b)) ≤ C*V.card) :
    let m : ℝ := (A \ B).card
    objective A I X ≤ objective B I X + m/θ * Real.log (C*V.card/m) := by
  exact (objective_le_objective_add_deleted A B I X nonneg).trans
    (add_le_add_left (deleted_load_le_log_moment (A \ B) V (sdiff_subset.trans sub)
      omitted X θ C pos moment) _)

/-- The supremum of the weighted objectives on the finite price cube. -/
noncomputable def weightedOptimum (A I P : Finset ℕ) : ℝ :=
  sSup {q | ∃ w : ℕ → ℝ, (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) ∧
    q = objective A I (load P (fun b p => (b.factorization p : ℝ)) w)}

/-- A uniform bound on the objectives of nonnegative value transfers
to the optimum, without a choice of maximizing prices. -/
theorem weightedOptimum_stability_of_moment (A B P : Finset ℕ) (s M : ℕ) (θ C : ℝ)
    (aBounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (bBounds : ∀ b ∈ B, 0 < b ∧ b ≤ M)
    (omitted : (A \ B).Nonempty) (pos : 0 < θ) (big : 1 ≤ C)
    (moment : ∀ w : ℕ → ℝ, (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) →
      let X := load P (fun b p => (b.factorization p : ℝ)) w
      0 ≤ objective A (window s M) X →
      (∑ b ∈ window 0 M, Real.exp (θ*X b)) ≤ C*(window 0 M).card) :
    let m : ℝ := (A \ B).card
    weightedOptimum A (window s M) P ≤
      weightedOptimum B (window s M) P + m/θ * Real.log (C*(window 0 M).card/m) := by
  let I := window s M
  let V := window 0 M
  let U := A \ B
  let m : ℝ := U.card
  let X := fun w : ℕ → ℝ => load P (fun (b : ℕ) p => (b.factorization p : ℝ)) w
  let Q := fun T : Finset ℕ => {q | ∃ w : ℕ → ℝ, (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) ∧
    q = objective T I (X w)}
  have bdd : BddAbove (Q B) := by
    refine ⟨(tau B I : ℝ),?_⟩
    rintro q ⟨w,weights,rfl⟩
    exact weighted_objective_le_tau B M s P w bBounds (fun p hp => (weights p hp).1)
  have zero (T : Finset ℕ) : (0 : ℝ) ∈ Q T := by
    exact ⟨fun _ => 0,by simp,by simp [objective,X,load]⟩
  have sub : A ⊆ V := fun a ha =>
    mem_Ioc.mpr ⟨(aBounds a ha).1,by simpa using (aBounds a ha).2⟩
  have mp : 0 < m := by dsimp [m,U]; exact_mod_cast card_pos.mpr omitted
  have mv : m ≤ (V.card : ℝ) := by
    dsimp [m]
    exact_mod_cast card_le_card (sdiff_subset.trans sub : U ⊆ V)
  have err : 0 ≤ m/θ * Real.log (C*V.card/m) := by
    apply mul_nonneg (div_nonneg mp.le pos.le) (Real.log_nonneg _)
    apply (le_div_iff₀ mp).mpr
    simpa using mv.trans (le_mul_of_one_le_left (Nat.cast_nonneg V.card) big)
  change sSup (Q A) ≤ sSup (Q B) + m/θ * Real.log (C*V.card/m)
  apply csSup_le ⟨0,zero A⟩
  rintro _ ⟨w,weight,rfl⟩
  by_cases h : 0 ≤ objective A I (X w)
  · have loadPos (b : ℕ) (_ : b ∈ B) : 0 ≤ X w b :=
      sum_nonneg fun p hp => mul_nonneg (weight p hp).1 (Nat.cast_nonneg _)
    have fixed := objective_stability_of_exponential_moment A B V I (X w) θ C
      sub omitted loadPos pos (moment w weight h)
    exact fixed.trans (add_le_add_right (le_csSup bdd ⟨w,weight,rfl⟩) _)
  · exact (le_of_not_ge h).trans (add_nonneg (le_csSup bdd (zero B)) err)

end Erdos708
