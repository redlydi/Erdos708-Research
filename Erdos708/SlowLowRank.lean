import Erdos708.ArithmeticMoments
import Erdos708.AnalyticFiniteInputs

namespace Erdos708
open Finset
noncomputable section

/-- §6: mark the largest prime only, not every prime in the cofactor. -/
theorem slow_low_rank_marked_weight (P : Finset ℕ) (Z N : ℕ) (z : 1 < Z) (C : ℝ)
    (c : 0 ≤ C) (primes : ∀ p ∈ P, p.Prime) (S : Finset (Finset ℕ))
    (subsets : ∀ D ∈ S, D ⊆ P ∧ D.Nonempty ∧ D.prod id ≤ N)
    (marked : ∀ D ∈ S, ∀ h : D.Nonempty, Z ≤ D.max' h) :
    (∑ D ∈ S, C^D.card) ≤
      C*((N : ℝ)*Real.log 4/Real.log Z)*Real.exp (C*∑ p ∈ P, (1 : ℝ)/p) := by
  classical
  let T := fun E : Finset ℕ => P.filter (fun p => Z ≤ p ∧ p ≤ N/(E.prod id))
  let W := P.powerset.sigma T
  let mark := fun D : Finset ℕ => if h : D.Nonempty then D.max' h else 0
  let splitD := fun D => (⟨D.erase (mark D),mark D⟩ : Σ _ : Finset ℕ, ℕ)
  let wt := fun a : Σ _ : Finset ℕ, ℕ => C*C^a.1.card
  have zR : (1 : ℝ) < Z := by exact_mod_cast z
  have lp := Real.log_pos zR
  have chosen (D : Finset ℕ) (h : D ∈ S) : mark D ∈ D := by
    have ne := (subsets D h).2.1
    simp only [mark,dif_pos ne]
    exact max'_mem D ne
  have into : S.image splitD ⊆ W := by
    intro a ha
    obtain ⟨D,hD,rfl⟩ := mem_image.mp ha
    obtain ⟨inc,ne,cap⟩ := subsets D hD
    have pP := inc (chosen D hD)
    have sub := (erase_subset (mark D) D).trans inc
    have big : Z ≤ mark D := by simpa only [mark,dif_pos ne] using marked D hD ne
    have pos : 0 < (D.erase (mark D)).prod id :=
      prod_pos fun p hp => (primes p (sub hp)).pos
    refine mem_sigma.mpr ⟨mem_powerset.mpr sub,mem_filter.mpr ⟨pP,big,?_⟩⟩
    change mark D ≤ N/(D.erase (mark D)).prod id
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [mul_comm]
    exact le_trans (le_of_eq (prod_erase_mul D id (chosen D hD))) cap
  have inj : Set.InjOn splitD (↑S : Set (Finset ℕ)) := by
    intro D hD E hE eq
    have same := congrArg (fun a : Σ _ : Finset ℕ, ℕ => insert a.2 a.1) eq
    simpa only [splitD,insert_erase (chosen D hD),insert_erase (chosen E hE)] using same
  have sumImage : (∑ D ∈ S, C^D.card) = ∑ a ∈ S.image splitD, wt a := by
    rw [sum_image (fun _ hu _ hv h => inj hu hv h)]
    apply sum_congr rfl
    intro D hD
    have e := card_erase_add_one (chosen D hD)
    change C^D.card = C*C^(D.erase (mark D)).card
    rw [← e,pow_succ,mul_comm]
  let K := C*((N : ℝ)*Real.log 4/Real.log Z)
  have kn : 0 ≤ K := by
    exact mul_nonneg c (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) lp.le)
  rw [sumImage]
  refine (sum_le_sum_of_subset_of_nonneg into (fun a _ _ => mul_nonneg c (pow_nonneg c _))).trans ?_
  rw [sum_sigma]
  calc
    _ ≤ ∑ E ∈ P.powerset, K*(C^E.card/((E.prod id : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro E hE
      have pos : 0 < E.prod id := prod_pos fun p hp => (primes p (mem_powerset.mp hE hp)).pos
      have posR : (0 : ℝ) < (E.prod id : ℕ) := by exact_mod_cast pos
      have count := large_prime_count_log_le (T E) Z (N/(E.prod id)) z
        (fun p hp => primes p (mem_filter.mp hp).1)
        (fun p hp => (mem_filter.mp hp).2)
      have rat : ((N/E.prod id : ℕ) : ℝ) ≤ (N : ℝ)/((E.prod id : ℕ) : ℝ) := by
        apply (le_div_iff₀ posR).mpr
        exact_mod_cast Nat.div_mul_le_self N (E.prod id)
      have cl : ((T E).card : ℝ) ≤ ((N : ℝ)/((E.prod id : ℕ) : ℝ))*Real.log 4/Real.log Z := by
        apply (le_div_iff₀ lp).mpr
        exact count.trans (mul_le_mul_of_nonneg_right rat (Real.log_nonneg (by norm_num)))
      simp only [wt,sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right cl (mul_nonneg c (pow_nonneg c _))).trans_eq ?_
      dsimp [K]
      ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        (subproduct_reciprocal_weight_le P C c) kn


/-- §6: truncating rank costs a power of reciprocal mass instead of its exponential. -/
theorem slow_low_rank_marked_count (P : Finset ℕ) (Z N r : ℕ) (z : 1 < Z)
    (primes : ∀ p ∈ P, p.Prime) (S : Finset (Finset ℕ))
    (subsets : ∀ D ∈ S, D ⊆ P ∧ D.Nonempty ∧ D.prod id ≤ N)
    (marked : ∀ D ∈ S, ∀ h : D.Nonempty, Z ≤ D.max' h)
    (rank : ∀ D ∈ S, D.card ≤ r) :
    (S.card:ℝ) ≤
      ((1+reciprocalMass P)^r)*((N:ℝ)*Real.log 4/Real.log Z)*Real.exp 1 := by
  classical
  let μ := reciprocalMass P
  let C := 1/(1+μ)
  have mn : 0 ≤ μ := sum_nonneg fun _ _ => by positivity
  have cp : 0 < C := by dsimp [C]; positivity
  have cu : C ≤ 1 := by
    dsimp [C]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have lower : (S.card:ℝ)*C^r ≤ ∑ D ∈ S, C^D.card := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro D hD
    exact pow_le_pow_of_le_one cp.le cu (rank D hD)
  have upper := slow_low_rank_marked_weight P Z N z C cp.le primes S subsets marked
  have expo : Real.exp (C*μ) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    dsimp [C]
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have K : 0 ≤ (N:ℝ)*Real.log 4/Real.log Z :=
    div_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast z.le))
  have hi : (∑ D ∈ S, C^D.card) ≤ ((N:ℝ)*Real.log 4/Real.log Z)*Real.exp 1 :=
    upper.trans (mul_le_mul (by nlinarith [mul_nonneg (sub_nonneg.mpr cu) K]) expo
      (Real.exp_pos _).le (by positivity))
  have inv : C^r*(1+μ)^r = 1 := by
    rw [← mul_pow]
    have eq : C*(1+μ)=1 := by dsimp [C]; field_simp [show 1+μ ≠ 0 by linarith]
    rw [eq,one_pow]
  calc
    (S.card:ℝ) = ((S.card:ℝ)*C^r)*(1+μ)^r := by rw [mul_assoc,inv,mul_one]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_right (lower.trans hi) (by positivity : 0 ≤ (1+μ)^r)
      convert hh using 1 <;> ring

end
end Erdos708
