import Erdos708.JointActualArithmetic

namespace Erdos708
open Finset Filter Real
open scoped Topology
noncomputable section

/-!
Source: `reports/05-global/erdos708-stage4-joint-threshold-duality.md`,
§3, lines 49–55. The estimates below apply the finite product law
and interpolation to the actual prime bands. They do not construct the
marked Poisson limit or the ABT spacing coupling.
-/

/-- Positivity and total mass of the actual independent mask law. -/
theorem joint_actual_bernoulli_probability (c t : ℝ) (P : Finset ℕ)
    (sub : P ⊆ jointActualPrimeBand c 1 t) :
    (∀ B ∈ P.powerset, 0 ≤ jointBernoulliMass P (fun p => 1/(p:ℝ)) B) ∧
    (∑ B ∈ P.powerset, jointBernoulliMass P (fun p => 1/(p:ℝ)) B) = 1 := by
  classical
  constructor
  · intro B hb
    unfold jointBernoulliMass
    apply mul_nonneg <;> apply prod_nonneg
    · intro p hp
      positivity
    · intro p hp
      have pp := ((joint_actual_prime_band_mem c 1 t p).mp
        (sub (mem_sdiff.mp hp).1)).1
      have pr : (1:ℝ) ≤ p := by exact_mod_cast pp.one_lt.le
      exact sub_nonneg.mpr ((div_le_one (by linarith : (0:ℝ) < p)).mpr pr)
  · simpa only [empty_subset,if_true,prod_empty] using
      joint_bernoulli_inclusion P ∅ (fun p => 1/(p:ℝ)) (empty_subset P)

/-- The uniform exponential moment in the written proof, with its mass
bound supplied by the actual prime band, uniformly in all prices. -/
theorem joint_actual_independent_exponential_bound (c : ℝ) (cp : 0 < c) (cu : c < 1) :
    ∀ᶠ t : ℝ in atTop, ∀ P ⊆ jointActualPrimeBand c 1 t,
      ∀ w : ℕ → ℝ, (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) →
      (∑ B ∈ P.powerset, jointBernoulliMass P (fun p => 1/(p:ℝ)) B *
        exp (B.sum w)) ≤ exp ((exp 1-1)*(log (1/c)+1)) := by
  filter_upwards [joint_actual_eventual_mass_bound c cp cu] with t ht
  intro P sub w wp
  have rp (p : ℕ) (hp : p ∈ P) : 0 ≤ (1:ℝ)/p ∧ (1:ℝ)/p ≤ 1 := by
    have pp := ((joint_actual_prime_band_mem c 1 t p).mp (sub hp)).1
    have pr : (1:ℝ) ≤ p := by exact_mod_cast pp.one_lt.le
    exact ⟨by positivity,(div_le_one (by linarith : (0:ℝ) < p)).mpr pr⟩
  have h := joint_independent_exponential_moment P (fun p => 1/(p:ℝ)) w rp
    (fun p hp => (wp p hp).2)
  change (∑ B ∈ P.powerset, jointBernoulliMass P (fun p => 1/(p:ℝ)) B *
    exp (B.sum w)) ≤ _ at h
  exact h.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (ht P sub)
    (by linarith [Real.add_one_le_exp (1:ℝ)])))

/-- Uniform integrability of the independent hinges on the actual
arithmetic instances. This is the exponential-tail step at source line 49.
The checked scalar-index tail estimate is written here on finite masks. -/
theorem joint_actual_independent_hinge_tail (c : ℝ) (cp : 0 < c) (cu : c < 1) :
    ∀ᶠ t : ℝ in atTop, ∀ P ⊆ jointActualPrimeBand c 1 t,
      ∀ w : ℕ → ℝ, (∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 1) →
      ∀ d : ℝ, 0 ≤ d → ∀ K : ℝ,
      (∑ B ∈ P.powerset.filter (fun B => K ≤ B.sum w),
        jointBernoulliMass P (fun p => 1/(p:ℝ)) B * max (B.sum w-d) 0) ≤
      (2*exp (-K/2))*exp ((exp 1-1)*(log (1/c)+1)) := by
  classical
  filter_upwards [joint_actual_independent_exponential_bound c cp cu] with t ht
  intro P sub w wp d dp K
  let m := jointBernoulliMass P (fun p => 1/(p:ℝ))
  have mp := (joint_actual_bernoulli_probability c t P sub).1
  have xp (B : Finset ℕ) (hb : B ∈ P.powerset) : 0 ≤ B.sum w :=
    sum_nonneg fun p hp => (wp p (mem_powerset.mp hb hp)).1
  have point (B : Finset ℕ) (hb : B ∈ P.powerset.filter (fun B => K ≤ B.sum w)) :
      m B*max (B.sum w-d) 0 ≤ (2*exp (-K/2))*(m B*exp (B.sum w)) := by
    obtain ⟨bs,hK⟩ := mem_filter.mp hb
    have a : max (B.sum w-d) 0 ≤ B.sum w := max_le (by linarith) (xp B bs)
    have b : B.sum w ≤ 2*exp (B.sum w/2) := by
      linarith [Real.add_one_le_exp (B.sum w/2)]
    have e : exp (B.sum w/2) ≤ exp (-K/2)*exp (B.sum w) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (by linarith)
    have all := a.trans (b.trans (mul_le_mul_of_nonneg_left e
      (by norm_num : (0:ℝ) ≤ 2)))
    have paid := mul_le_mul_of_nonneg_left all (mp B bs)
    change m B*max (B.sum w-d) 0 ≤ _ at paid
    convert paid using 1 <;> ring
  have tail : (∑ B ∈ P.powerset.filter (fun B => K ≤ B.sum w), m B*exp (B.sum w)) ≤
      ∑ B ∈ P.powerset, m B*exp (B.sum w) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun B hb _ => mul_nonneg (mp B hb) (exp_pos _).le)
  calc
    _ ≤ ∑ B ∈ P.powerset.filter (fun B => K ≤ B.sum w),
        (2*exp (-K/2))*(m B*exp (B.sum w)) := sum_le_sum point
    _ = (2*exp (-K/2))*(∑ B ∈ P.powerset.filter (fun B => K ≤ B.sum w),
        m B*exp (B.sum w)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (tail.trans (ht P sub w wp)) (by positivity)

private theorem joint_actual_hinge_threshold (x d e : ℝ) :
    |max (x-d) 0-max (x-e) 0| ≤ |d-e| := by
  have a := le_abs_self (d-e)
  have b := neg_abs_le (d-e)
  apply abs_le.mpr
  simp only [max_def]
  split_ifs <;> constructor <;> linarith

/-- Moving the subsequential threshold `d` causes no error larger than
its displacement in the actual independent expectation. -/
theorem joint_actual_independent_threshold_lipschitz (c t : ℝ) (P : Finset ℕ)
    (sub : P ⊆ jointActualPrimeBand c 1 t) (w : ℕ → ℝ) (d e : ℝ) :
    |(∑ B ∈ P.powerset, jointBernoulliMass P (fun p => 1/(p:ℝ)) B *
        max (B.sum w-d) 0) -
      (∑ B ∈ P.powerset, jointBernoulliMass P (fun p => 1/(p:ℝ)) B *
        max (B.sum w-e) 0)| ≤ |d-e| := by
  obtain ⟨mp,total⟩ := joint_actual_bernoulli_probability c t P sub
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ B ∈ P.powerset, jointBernoulliMass P (fun p => 1/(p:ℝ)) B * |d-e| := by
      apply sum_le_sum
      intro B hb
      rw [← mul_sub,abs_mul,abs_of_nonneg (mp B hb)]
      exact mul_le_mul_of_nonneg_left (joint_actual_hinge_threshold (B.sum w) d e) (mp B hb)
    _ = _ := by rw [← sum_mul,total,one_mul]

/-- Uniform continuity in `d` of each interpolating finite difference,
as required when using the factorial measures in source line 55. -/
theorem joint_actual_delta_threshold_lipschitz (w : ℕ → ℝ) (D : Finset ℕ) (d e : ℝ) :
    |maskDelta (fun B => max (B.sum w-d-1) 0) D -
      maskDelta (fun B => max (B.sum w-e-1) 0) D| ≤ (2:ℝ)^D.card*|d-e| := by
  unfold maskDelta
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _B ∈ D.powerset, |d-e| := by
      apply sum_le_sum
      intro B _
      rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      convert joint_actual_hinge_threshold (B.sum w-1) d e using 1 <;> ring_nf
    _ = _ := by simp [nsmul_eq_mul]

/-- The source's logarithmic feasibility and the exact integer product
cutoff agree, including equality on the product boundary. -/
theorem joint_actual_log_feasible (c t : ℝ) (tp : 0 < t) (P D : Finset ℕ)
    (sub : P ⊆ jointActualPrimeBand c 1 t) (ds : D ⊆ P) :
    (∑ p ∈ D, log (p:ℝ)/t) ≤ 1 ↔ D.prod id ≤ ⌊exp t⌋₊ := by
  have pp (p : ℕ) (hp : p ∈ D) : (0:ℝ) < p := by
    have h := ((joint_actual_prime_band_mem c 1 t p).mp (sub (ds hp))).1
    exact_mod_cast h.pos
  have pos : (0:ℝ) < ((D.prod id:ℕ):ℝ) := by
    exact_mod_cast (prod_pos fun p hp =>
      ((joint_actual_prime_band_mem c 1 t p).mp (sub (ds hp))).1.pos)
  have logs : log (((D.prod id:ℕ):ℝ)) = ∑ p ∈ D, log (p:ℝ) := by
    rw [Nat.cast_prod]
    exact Real.log_prod D (fun p => (p:ℝ)) (fun p hp => (pp p hp).ne')
  have divide : (∑ p ∈ D, log (p:ℝ)/t) = (∑ p ∈ D, log (p:ℝ))/t := by
    simp only [div_eq_mul_inv,sum_mul]
  rw [divide,← logs,div_le_iff₀ tp,one_mul,log_le_iff_le_exp pos]
  exact (Nat.le_floor_iff (exp_pos t).le).symm

/-- The arithmetic feasible masks have exactly the degree cap used in
the written finite factorial expansion, including the case `1/c` is integral. -/
theorem joint_actual_feasible_rank (c t : ℝ) (cp : 0 < c) (tp : 0 < t)
    (P D : Finset ℕ) (sub : P ⊆ jointActualPrimeBand c 1 t)
    (ds : D ⊆ P) (feasible : D.prod id ≤ ⌊exp t⌋₊) : D.card ≤ ⌊1/c⌋₊ := by
  have lower : exp ((c*(D.card:ℝ))*t) ≤ ((D.prod id:ℕ):ℝ) := by
    calc
      _ = (exp (c*t))^D.card := by
        rw [show c*(D.card:ℝ)*t = (D.card:ℝ)*(c*t) by ring,exp_nat_mul]
      _ = ∏ _p ∈ D, exp (c*t) := by simp
      _ ≤ ∏ p ∈ D, (p:ℝ) := prod_le_prod (fun _ _ => (exp_pos _).le)
        (fun p hp => ((joint_actual_prime_band_mem c 1 t p).mp (sub (ds hp))).2.1)
      _ = _ := by simp
  have upper : ((D.prod id:ℕ):ℝ) ≤ exp t :=
    (by exact_mod_cast feasible : ((D.prod id:ℕ):ℝ) ≤ (⌊exp t⌋₊:ℕ)).trans
      (Nat.floor_le (exp_pos _).le)
  have h := exp_le_exp.mp (lower.trans upper)
  have cost : c*(D.card:ℝ) ≤ 1 := (mul_le_mul_right tp).mp (by simpa using h)
  exact Nat.le_floor ((le_div_iff₀ cp).mpr (by nlinarith only [cost]))

/-- The inverse functional is a finite sum over the precise rank range
in source line 55. No high-order remainder or assumed moment law appears. -/
theorem joint_actual_inverse_by_rank (c t : ℝ) (cp : 0 < c) (tp : 0 < t)
    (P : Finset ℕ) (sub : P ⊆ jointActualPrimeBand c 1 t) (a : Finset ℕ → ℝ) :
    (∑ D ∈ P.powerset.filter (fun D => D.prod id ≤ ⌊exp t⌋₊), a D) =
      ∑ j ∈ range (⌊1/c⌋₊+1),
        ∑ D ∈ (P.powersetCard j).filter (fun D => D.prod id ≤ ⌊exp t⌋₊), a D := by
  classical
  let S := P.powerset.filter (fun D => D.prod id ≤ ⌊exp t⌋₊)
  have maps (D : Finset ℕ) (hd : D ∈ S) : D.card ∈ range (⌊1/c⌋₊+1) := by
    obtain ⟨hs,hf⟩ := mem_filter.mp hd
    exact mem_range.mpr (Nat.lt_succ_of_le
      (joint_actual_feasible_rank c t cp tp P D sub (mem_powerset.mp hs) hf))
  have part := sum_fiberwise_of_maps_to (s := S) (t := range (⌊1/c⌋₊+1))
    (g := Finset.card) maps a
  have fiber (j : ℕ) : S.filter (fun D => D.card = j) =
      (P.powersetCard j).filter (fun D => D.prod id ≤ ⌊exp t⌋₊) := by
    ext D
    simp only [S,mem_filter,mem_powerset,mem_powersetCard]
    tauto
  change S.sum a = _
  rw [← part]
  apply sum_congr rfl
  intro j _
  rw [fiber]

end
end Erdos708
