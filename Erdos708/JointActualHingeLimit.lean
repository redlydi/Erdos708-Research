import Erdos708.JointActualHinges
import Erdos708.JointActualLimits
import Mathlib.Topology.ContinuousMap.Weierstrass

namespace Erdos708
open Finset Filter Real MeasureTheory
open scoped Topology Polynomial

noncomputable section

/-- Bounded continuous tests of the exponentiated load converge from the Laplace
transforms at the nonnegative integers. -/
theorem joint_laplace_compact_test {ι : Type*} (F : ℕ → Finset ι)
    (m x : ℕ → ι → ℝ)
    (mp : ∀ n i, i ∈ F n → 0 ≤ m n i)
    (total : ∀ n, (F n).sum (m n) = 1)
    (xp : ∀ n i, i ∈ F n → 0 ≤ x n i)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (vp : ∀ᵐ y ∂ν, 0 ≤ y)
    (lap : ∀ k : ℕ, Tendsto (fun n => ∑ i ∈ F n, m n i * exp (-(k:ℝ)*x n i))
      atTop (𝓝 (∫ y, exp (-(k:ℝ)*y) ∂ν)))
    (f : ℝ → ℝ) (fc : ContinuousOn f (Set.Icc 0 1)) :
    Tendsto (fun n => ∑ i ∈ F n, m n i*f (exp (-x n i))) atTop
      (𝓝 (∫ y, f (exp (-y)) ∂ν)) := by
  classical
  let z : ℝ → ℝ := fun y => exp (-y)
  have zi (y : ℝ) (hy : 0 ≤ y) : z y ∈ Set.Icc (0:ℝ) 1 :=
    ⟨(exp_pos _).le, (exp_le_one_iff.mpr (neg_nonpos.mpr hy))⟩
  have zc : Continuous z := Real.continuous_exp.comp continuous_neg
  have comp_integrable (g : ℝ → ℝ) (gc : ContinuousOn g (Set.Icc (0:ℝ) 1)) :
      Integrable (g ∘ z) ν := by
    let h : ℝ → ℝ := fun y => g (z (max y 0))
    have hz : Continuous (fun y : ℝ => z (max y 0)) :=
      zc.comp (continuous_id.max continuous_const)
    have hc : Continuous h := gc.comp_continuous hz (fun y => zi _ (le_max_right _ _))
    obtain ⟨C,hC⟩ := (isCompact_Icc.image_of_continuousOn gc).isBounded.exists_norm_le
    have H : ∀ y, ‖h y‖ ≤ C := fun y => hC _ ⟨_,zi _ (le_max_right _ _),rfl⟩
    refine ( (MemLp.of_bound hc.aestronglyMeasurable C (.of_forall H)).integrable (show (1:ENNReal) ≤ ⊤ from le_top)).congr ?_
    filter_upwards [vp] with y hy
    simp [h,Function.comp_def,max_eq_left hy]
  have zpow (y : ℝ) (k : ℕ) : z y ^ k = exp (-(k:ℝ)*y) := by
    rw [show -(k:ℝ)*y = (k:ℝ)*(-y) by ring, exp_nat_mul]
  have poly (p : ℝ[X]) : Tendsto (fun n => ∑ i ∈ F n, m n i * p.eval (z (x n i)))
      atTop (𝓝 (∫ y, p.eval (z y) ∂ν)) := by
    have ht (k : ℕ) : Tendsto
        (fun n => p.coeff k * ∑ i ∈ F n, m n i * z (x n i)^k) atTop
        (𝓝 (p.coeff k * ∫ y, z y^k ∂ν)) := by
      simpa only [zpow] using (lap k).const_mul (p.coeff k)
    have h := tendsto_finset_sum p.support (fun k _ => ht k)
    have left (n : ℕ) :
        (∑ i ∈ F n, m n i * p.eval (z (x n i))) =
        ∑ k ∈ p.support, p.coeff k * ∑ i ∈ F n, m n i*z (x n i)^k := by
      simp only [Polynomial.eval_eq_sum,Polynomial.sum,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro k _
      apply sum_congr rfl
      intro i _
      ring
    have right : (∫ y, p.eval (z y) ∂ν) =
        ∑ k ∈ p.support, p.coeff k * ∫ y, z y^k ∂ν := by
      simp only [Polynomial.eval_eq_sum,Polynomial.sum]
      rw [integral_finset_sum]
      · simp only [integral_const_mul]
      · intro k _
        exact (comp_integrable (fun y => y^k) (continuous_id.pow k).continuousOn).const_mul _
    simpa only [left,right] using h
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f fc (ε/3) (by linarith)
  have source (n : ℕ) : |(∑ i ∈ F n, m n i*f (z (x n i))) -
      (∑ i ∈ F n, m n i*p.eval (z (x n i)))| ≤ ε/3 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ F n, m n i * (ε/3) := by
        apply sum_le_sum
        intro i hi
        rw [← mul_sub,abs_mul,abs_of_nonneg (mp n i hi),abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (hp _ (zi _ (xp n i hi))).le (mp n i hi)
      _ = _ := by rw [← sum_mul,total,one_mul]
  have if' := comp_integrable f fc
  have ip := comp_integrable p.eval p.continuous.continuousOn
  have target : |(∫ y, p.eval (z y) ∂ν) - (∫ y, f (z y) ∂ν)| ≤ ε/3 := by
    change |(∫ y, ((fun a => p.eval a) ∘ z) y ∂ν) - (∫ y, (f ∘ z) y ∂ν)| ≤ ε/3
    rw [← integral_sub ip if']
    refine abs_integral_le_integral_abs.trans ?_
    have h := integral_mono_ae (ip.sub if').abs (integrable_const (ε/3)) (μ := ν) (by
      filter_upwards [vp] with y hy
      exact (hp _ (zi _ hy)).le)
    simpa using h
  filter_upwards [Metric.tendsto_nhds.mp (poly p) (ε/3) (by linarith)] with n hn
  rw [Real.dist_eq] at hn ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp (source n)).1,(abs_lt.mp hn).1,
      (abs_le.mp target).1], by linarith [(abs_le.mp (source n)).2,(abs_lt.mp hn).2,
      (abs_le.mp target).2]⟩


/-- The nonnegative hinge follows by applying compact tests and paying the
uniform exponential tail. -/
theorem joint_laplace_hinge_limit {ι : Type*} (F : ℕ → Finset ι)
    (m x : ℕ → ι → ℝ)
    (mp : ∀ n i, i ∈ F n → 0 ≤ m n i)
    (total : ∀ n, (F n).sum (m n) = 1)
    (xp : ∀ n i, i ∈ F n → 0 ≤ x n i)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (vp : ∀ᵐ y ∂ν, 0 ≤ y)
    (lap : ∀ k : ℕ, Tendsto (fun n => ∑ i ∈ F n, m n i * exp (-(k:ℝ)*x n i))
      atTop (𝓝 (∫ y, exp (-(k:ℝ)*y) ∂ν)))
    (C : ℝ)
    (src : ∀ᶠ n in atTop, ∑ i ∈ F n, m n i * exp (x n i) ≤ C)
    (vi : Integrable Real.exp ν) (tgt : (∫ y, exp y ∂ν) ≤ C)
    (d : ℝ) (dp : 0 ≤ d) :
    Tendsto (fun n => ∑ i ∈ F n, m n i * max (x n i-d) 0) atTop
      (𝓝 (∫ y, max (y-d) 0 ∂ν)) := by
  let H : ℝ → ℝ := fun y => max (y-d) 0
  have Hc : Continuous H := (continuous_id.sub continuous_const).max continuous_const
  have Hp (y : ℝ) : 0 ≤ H y := le_max_right _ _
  have Hle (y : ℝ) (hy : 0 ≤ y) : H y ≤ y := max_le (sub_le_self _ dp) hy
  have yi (y : ℝ) : y ≤ exp y := by linarith [Real.add_one_le_exp y]
  have hi : Integrable H ν := vi.mono' Hc.aestronglyMeasurable (by
    filter_upwards [vp] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (Hp y)]
    exact (Hle y hy).trans (yi y))
  have small : Tendsto (fun K : ℝ => (2*exp (-K/2))*C) atTop (𝓝 0) := by
    have h : Tendsto (fun K : ℝ => -K/2) atTop atBot := by
      have h' := (tendsto_const_mul_atBot_of_neg (by norm_num : -(1:ℝ)/2 < 0)).mpr
        (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
      convert h' using 1
      ext K
      simp only [id_eq]
      ring
    simpa using ((Real.tendsto_exp_atBot.comp h).const_mul 2).mul_const C
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨K,hK⟩ := (eventually_ge_atTop (0:ℝ)).and
    (small.eventually (eventually_lt_nhds (show (0:ℝ)<ε/3 by linarith))) |>.exists
  obtain ⟨Kp,eb⟩ := hK
  let f : ℝ → ℝ := fun z => H (-(log (max z (exp (-K)))))
  have fc : Continuous f := Hc.comp ((continuous_id.max continuous_const).log
    (fun z => ((exp_pos (-K)).trans_le (le_max_right z _)).ne')).neg
  have cl (y : ℝ) : f (exp (-y)) = H (min y K) := by
    dsimp [f]
    by_cases h : y ≤ K
    · rw [max_eq_left (exp_le_exp.mpr (neg_le_neg h)),log_exp,neg_neg,min_eq_left h]
    · have h' := (le_of_not_ge h)
      rw [max_eq_right (exp_le_exp.mpr (neg_le_neg h')),log_exp,neg_neg,min_eq_right h']
  have hc : Continuous (fun y : ℝ => H (min y K)) :=
    Hc.comp (continuous_id.min continuous_const)
  have cuti : Integrable (fun y => H (min y K)) ν := vi.mono' hc.aestronglyMeasurable (by
    filter_upwards [vp] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (Hp _)]
    exact (Hle _ (le_min hy Kp)).trans ((min_le_left _ _).trans (yi y)))
  have diff (y : ℝ) (hy : 0 ≤ y) :
      0 ≤ H y-H (min y K) ∧ H y-H (min y K) ≤ (2*exp (-K/2))*exp y := by
    have mono : H (min y K) ≤ H y :=
      max_le_max (sub_le_sub_right (min_le_left _ _) _) le_rfl
    refine ⟨sub_nonneg.mpr mono,?_⟩
    by_cases h : y ≤ K
    · rw [min_eq_left h,sub_self]; positivity
    · have h' : K ≤ y := le_of_not_ge h
      have hh : y ≤ 2*exp (y/2) := by linarith [Real.add_one_le_exp (y/2)]
      have ee : exp (y/2) ≤ exp (-K/2)*exp y := by
        rw [← exp_add]
        exact exp_le_exp.mpr (by linarith)
      calc
        _ ≤ H y := sub_le_self _ (Hp _)
        _ ≤ y := Hle _ hy
        _ ≤ 2*exp (y/2) := hh
        _ ≤ 2*(exp (-K/2)*exp y) := mul_le_mul_of_nonneg_left ee (by norm_num)
        _ = _ := by ring
  have mid := joint_laplace_compact_test F m x mp total xp ν vp lap f fc.continuousOn
  simp only [cl] at mid
  have target : |(∫ y, H (min y K) ∂ν)-(∫ y, H y ∂ν)| ≤ (2*exp (-K/2))*C := by
    rw [abs_sub_comm,← integral_sub hi cuti,abs_of_nonneg]
    · calc
        _ ≤ ∫ y, (2*exp (-K/2))*exp y ∂ν := integral_mono_ae
          (hi.sub cuti) (vi.const_mul _) (by
            filter_upwards [vp] with y hy
            exact (diff y hy).2)
        _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left tgt (by positivity)
    · apply integral_nonneg_of_ae
      filter_upwards [vp] with y hy
      exact (diff y hy).1
  filter_upwards [src,Metric.tendsto_nhds.mp mid (ε/3) (by linarith)] with n hn hm
  have source : |(∑ i ∈ F n, m n i*H (x n i)) -
      (∑ i ∈ F n, m n i*H (min (x n i) K))| ≤ (2*exp (-K/2))*C := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ i ∈ F n, (2*exp (-K/2))*(m n i*exp (x n i)) := by
        apply sum_le_sum
        intro i hib
        have h := diff (x n i) (xp n i hib)
        rw [← mul_sub,abs_mul,abs_of_nonneg (mp n i hib),abs_of_nonneg h.1]
        calc
          _ ≤ m n i*((2*exp (-K/2))*exp (x n i)) := mul_le_mul_of_nonneg_left h.2 (mp n i hib)
          _ = _ := by ring
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hn (by positivity)
  change |(∑ i ∈ F n, m n i*H (x n i)) - (∫ y, H y ∂ν)| < ε
  rw [Real.dist_eq] at hm
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp source).1,(abs_lt.mp hm).1,
      (abs_le.mp target).1], by linarith [(abs_le.mp source).2,(abs_lt.mp hm).2,
      (abs_le.mp target).2]⟩


/-- The arithmetic independent model converges at a moving threshold once
the limiting compound load's transforms and exponential moment are identified. -/
theorem joint_actual_moving_hinge_from_law (c : ℝ) (cp : 0 < c) (cu : c < 1)
    (t : ℕ → ℝ) (grow : Tendsto t atTop atTop) (P : ℕ → Finset ℕ)
    (sub : ∀ n, P n ⊆ jointActualPrimeBand c 1 (t n))
    (w : ℕ → ℕ → ℝ) (wp : ∀ n, ∀ p ∈ P n, 0 ≤ w n p ∧ w n p ≤ 1)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (vp : ∀ᵐ y ∂ν, 0 ≤ y)
    (vi : Integrable Real.exp ν)
    (L : ℕ → ℝ)
    (intensity : ∀ k : ℕ, Tendsto (fun n => ∑ p ∈ P n,
      (1/(p:ℝ))*(exp (-(k:ℝ)*w n p)-1)) atTop (𝓝 (L k)))
    (law : ∀ k : ℕ, (∫ y, exp (-(k:ℝ)*y) ∂ν) = exp (L k))
    (dn : ℕ → ℝ) (d : ℝ) (dp : 0 ≤ d) (dlim : Tendsto dn atTop (𝓝 d)) :
    Tendsto (fun n => ∑ B ∈ (P n).powerset, jointBernoulliMass (P n) (fun p => 1/(p:ℝ)) B *
        max (B.sum (w n)-dn n) 0) atTop (𝓝 (∫ y, max (y-d) 0 ∂ν)) := by
  let C₀ := exp ((exp 1-1)*(log (1/c)+1))
  let C := max C₀ (∫ y, exp y ∂ν)
  let F : ℕ → Finset (Finset ℕ) := fun n => (P n).powerset
  let m : ℕ → Finset ℕ → ℝ := fun n =>
    jointBernoulliMass (P n) (fun p => 1/(p:ℝ))
  let x : ℕ → Finset ℕ → ℝ := fun n B => B.sum (w n)
  have prob (n : ℕ) := joint_actual_bernoulli_probability c (t n) (P n) (sub n)
  have xp (n : ℕ) (B : Finset ℕ) (hb : B ∈ F n) : 0 ≤ x n B :=
    sum_nonneg fun p hp => (wp n p (mem_powerset.mp hb hp)).1
  have lap (k : ℕ) : Tendsto
      (fun n => ∑ B ∈ F n, m n B*exp (-(k:ℝ)*x n B)) atTop
      (𝓝 (∫ y, exp (-(k:ℝ)*y) ∂ν)) := by
    rw [law k]
    exact joint_actual_independent_laplace_limit c cp cu t grow P sub w
      (fun n p hp => (wp n p hp).1) k (L k) (by positivity) (intensity k)
  have src : ∀ᶠ n in atTop, ∑ B ∈ F n, m n B * exp (x n B) ≤ C := by
    filter_upwards [grow.eventually (joint_actual_independent_exponential_bound c cp cu)]
      with n h
    exact (h (P n) (sub n) (w n) (wp n)).trans (le_max_left _ _)
  have fixed := joint_laplace_hinge_limit F m x (fun n => (prob n).1)
    (fun n => (prob n).2) xp ν vp lap C src vi (le_max_right _ _) d dp
  have close (n : ℕ) := joint_actual_independent_threshold_lipschitz c (t n) (P n)
    (sub n) (w n) (dn n) d
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [Metric.tendsto_nhds.mp fixed (ε/2) (by linarith),
    Metric.tendsto_nhds.mp dlim (ε/2) (by linarith)] with n hf hd
  rw [Real.dist_eq] at hf hd ⊢
  exact abs_lt.mpr ⟨by linarith [(abs_le.mp (close n)).1,(abs_lt.mp hf).1, (abs_lt.mp hd).2],
    by linarith [(abs_le.mp (close n)).2,(abs_lt.mp hf).2,(abs_lt.mp hd).2]⟩

end
end Erdos708
