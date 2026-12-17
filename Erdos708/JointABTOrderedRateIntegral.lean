import Erdos708.JointABTIncrementChart
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

namespace Erdos708
open MeasureTheory Set Real Finset
open scoped ENNReal
noncomputable section

/-- The unreduced Palm rate integrand after identifying the upper-tail
Gamma law and residual void probability. -/
def jointABTOrderedRateIntegrand (n : ℕ) (x : ℝ) (y : Fin (n+1) → ℝ)
    (w : Fin (n+1) → ℝ) : ℝ≥0∞ :=
  if StrictAnti w ∧ 0 < w (Fin.last n) then
    ENNReal.ofReal (w (Fin.last n) * exp (-(x*w 0 + ∑ j, w j*y j)))
  else 0

def jointABTOrderedRateIntegral (n : ℕ) (x : ℝ) (y : Fin (n+1) → ℝ) : ℝ≥0∞ :=
  ∫⁻ w, jointABTOrderedRateIntegrand n x y w

private theorem joint_abt_strict_anti_measurable (n : ℕ) :
    MeasurableSet {w : Fin (n+1) → ℝ | StrictAnti w} := by
  rw [show {w : Fin (n+1) → ℝ | StrictAnti w} = ⋂ i : Fin (n+1), ⋂ j : Fin (n+1),
      {w : Fin (n+1) → ℝ | i < j → w j < w i} by ext w; simp [StrictAnti]]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  by_cases h : i < j
  · simpa only [h,true_implies] using measurableSet_lt
      (measurable_pi_apply j : Measurable (fun w : Fin (n+1) → ℝ => w j))
      (measurable_pi_apply i)
  · simp [h]

theorem joint_abt_ordered_rate_integrand_measurable (n : ℕ) (x : ℝ) (y : Fin (n+1) → ℝ) :
    Measurable (jointABTOrderedRateIntegrand n x y) := by
  unfold jointABTOrderedRateIntegrand
  refine Measurable.ite ((joint_abt_strict_anti_measurable n).inter
    (measurableSet_lt measurable_const (measurable_pi_apply _))) ?_ measurable_const
  have sm : Measurable (fun w : Fin (n+1) → ℝ => ∑ j, w j*y j) :=
    Finset.measurable_sum _ fun j _ => (measurable_pi_apply j).mul measurable_const
  exact ((measurable_pi_apply (Fin.last n)).mul
    (((measurable_const.mul (measurable_pi_apply 0)).add sm).neg.exp)).ennreal_ofReal

private theorem joint_abt_cons_anti_iff (n : ℕ) (a : ℝ) (v : Fin (n+1) → ℝ) :
    StrictAnti (Fin.cons a v) ↔ StrictAnti v ∧ v 0 < a := by
  constructor
  · intro h
    exact ⟨fun i j hij => h (Fin.succ_lt_succ_iff.mpr hij),
      h (show (0 : Fin (n+2)) < (0 : Fin (n+1)).succ from Fin.succ_pos _)⟩
  · rintro ⟨h,ha⟩ i j hij
    refine Fin.cases ?_ (fun i hi => ?_) i hij
    · intro hj
      refine Fin.cases ?_ (fun j _ => ?_) j hj
      · exact fun h0 => (lt_irrefl _ h0).elim
      · exact (h.antitone (Fin.zero_le j)).trans_lt ha
    · refine Fin.cases ?_ (fun j hj => ?_) j hi
      · exact fun h0 => ((not_lt_of_ge (Fin.zero_le _)) h0).elim
      · exact h (Fin.succ_lt_succ_iff.mp hj)

private theorem joint_abt_rate_exp_lintegral (a t : ℝ) (ap : 0 < a) :
    (∫⁻ w : ℝ in Ioi t, ENNReal.ofReal (exp (-(a*w)))) =
      ENNReal.ofReal (exp (-(a*t))/a) := by
  have h := integral_exp_mul_Ioi (neg_lt_zero.mpr ap) t
  have ii : IntegrableOn (fun w : ℝ => exp (-(a*w))) (Ioi t) := by
    simpa only [neg_mul] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ap) t
  rw [← ofReal_integral_eq_lintegral_ofReal ii (.of_forall fun _ => (exp_pos _).le)]
  congr 1
  simp only [neg_mul] at h ⊢
  simpa only [neg_div_neg_eq] using h

/-- Fubini over the largest rate. Its lower endpoint is the next
rate, so the resulting exponential exactly updates x to x+y0. -/
theorem joint_abt_ordered_rate_step (n : ℕ) (x : ℝ) (y : Fin (n+2) → ℝ)
    (xp : 0 < x) (yp : ∀ i, 0 < y i) :
    jointABTOrderedRateIntegral (n+1) x y =
      ENNReal.ofReal (1/(x+y 0)) *
        jointABTOrderedRateIntegral n (x+y 0) (fun j => y j.succ) := by
  let a := x+y 0
  have ap : 0 < a := add_pos xp (yp 0)
  let H := jointABTOrderedRateIntegrand (n+1) x y
  have Hm := joint_abt_ordered_rate_integrand_measurable (n+1) x y
  let J (z : ℝ × (Fin (n+1) → ℝ)) := H (Fin.cons z.1 z.2)
  have jm : Measurable J := Hm.comp (joint_abt_cons_volume (n+1)).measurable
  have outer (v : Fin (n+1) → ℝ) :
      (∫⁻ w : ℝ, J (w,v)) =
        ENNReal.ofReal (1/a)*jointABTOrderedRateIntegrand n a (fun j => y j.succ) v := by
    by_cases h : StrictAnti v ∧ 0 < v (Fin.last n)
    · let B := v (Fin.last n) * exp (-(∑ j : Fin (n+1), v j*y j.succ))
      have Bp : 0 ≤ B := mul_nonneg h.2.le (exp_pos _).le
      have form (w : ℝ) :
          J (w,v) = (Ioi (v 0)).indicator
              (fun w => ENNReal.ofReal B * ENNReal.ofReal (exp (-(a*w)))) w := by
        change jointABTOrderedRateIntegrand (n+1) x y (Fin.cons w v) = _
        rw [jointABTOrderedRateIntegrand]
        have last : (Fin.cons w v : Fin (n+2) → ℝ) (Fin.last (n+1)) = v (Fin.last n) := by
          rw [← Fin.succ_last,Fin.cons_succ]
        by_cases hw : v 0 < w
        · rw [if_pos ⟨(joint_abt_cons_anti_iff n w v).mpr ⟨h.1,hw⟩,
              (last.symm ▸ h.2)⟩,last,indicator_of_mem (show w ∈ Ioi (v 0) from hw),← ENNReal.ofReal_mul Bp]
          rw [Fin.sum_univ_succ,Fin.cons_zero]
          simp only [Fin.cons_succ]
          have e : -(x*w+(w*y 0+∑ j : Fin (n+1), v j*y j.succ)) =
              -(∑ j : Fin (n+1), v j*y j.succ) + -(a*w) := by dsimp [a]; ring
          rw [e,exp_add,mul_assoc]
        · rw [if_neg (fun H => hw ((joint_abt_cons_anti_iff n w v).mp H.1).2),
            indicator_of_not_mem (show w ∉ Ioi (v 0) from hw)]
      simp_rw [form]
      rw [lintegral_indicator measurableSet_Ioi,lintegral_const_mul,
        joint_abt_rate_exp_lintegral a (v 0) ap,← ENNReal.ofReal_mul Bp,
        jointABTOrderedRateIntegrand,if_pos h,← ENNReal.ofReal_mul (one_div_nonneg.mpr ap.le)]
      · congr 1
        rw [show -(a*v 0 + ∑ j : Fin (n+1), v j*y j.succ) =
          -(∑ j : Fin (n+1), v j*y j.succ) + -(a*v 0) by ring,exp_add]
        dsimp [B]
        ring
      · fun_prop
    · have eq (w : ℝ) : J (w,v) = 0 := by
        change jointABTOrderedRateIntegrand (n+1) x y (Fin.cons w v) = _
        rw [jointABTOrderedRateIntegrand]
        apply if_neg
        intro H
        exact h ⟨((joint_abt_cons_anti_iff n w v).mp H.1).1,by
          rw [← Fin.succ_last,Fin.cons_succ] at H
          exact H.2⟩
      simp [eq,jointABTOrderedRateIntegrand,h]
  unfold jointABTOrderedRateIntegral
  rw [← (joint_abt_cons_volume (n+1)).lintegral_comp Hm]
  change (∫⁻ z, J z) = _
  rw [Measure.volume_eq_prod,lintegral_prod_symm' J jm]
  simp_rw [outer]
  exact lintegral_const_mul _ (joint_abt_ordered_rate_integrand_measurable n a _)


theorem joint_abt_ordered_rate_base (x : ℝ) (y : Fin 1 → ℝ)
    (xp : 0 < x) (yp : 0 < y 0) :
    jointABTOrderedRateIntegral 0 x y = ENNReal.ofReal (1/(x+y 0)^2) := by
  let a := x+y 0
  have ap : 0 < a := add_pos xp yp
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ℝ)
  have ep : MeasurePreserving e volume volume := volume_preserving_piUnique _
  let f (w : ℝ) : ℝ≥0∞ :=
    (Ioi (0:ℝ)).indicator (fun w => ENNReal.ofReal (w*exp (-(a*w)))) w
  have fm : Measurable f := (by fun_prop : Measurable (fun w : ℝ =>
    ENNReal.ofReal (w*exp (-(a*w))))).indicator measurableSet_Ioi
  have E (w : Fin 1 → ℝ) : jointABTOrderedRateIntegrand 0 x y w = f (e w) := by
    have hm : StrictAnti w := fun i j h => by
      exfalso
      change i.val < j.val at h
      omega
    have last : (Fin.last 0 : Fin 1) = 0 := rfl
    have ee : e w = w 0 := rfl
    unfold jointABTOrderedRateIntegrand f
    rw [ee]
    by_cases hw : 0 < w 0
    · rw [if_pos ⟨hm,last.symm ▸ hw⟩,last,Set.indicator_of_mem (show w 0 ∈ Set.Ioi (0:ℝ) from hw),
        Fin.sum_univ_one]
      congr 3
      dsimp [a]
      ring
    · rw [if_neg (fun H => hw (last ▸ H.2)),Set.indicator_of_not_mem (show w 0 ∉ Set.Ioi (0:ℝ) from hw)]
  unfold jointABTOrderedRateIntegral
  simp_rw [E]
  rw [ep.lintegral_comp fm]
  unfold f
  rw [lintegral_indicator measurableSet_Ioi]
  have base := integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ) < 2 by norm_num) ap
  rw [show (2:ℝ)-1=1 by norm_num] at base
  have g2 : Gamma (2:ℝ)=1 := by simpa using Gamma_nat_eq_factorial 1
  simp only [rpow_one,rpow_two,g2,mul_one] at base
  have hi : IntegrableOn (fun w : ℝ => w*exp (-(a*w))) (Set.Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at base
    exact (ne_of_gt (by positivity : 0 < (1/a)^2)) base.symm
  rw [← ofReal_integral_eq_lintegral_ofReal hi (by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with w hw
    exact mul_nonneg (mem_Ioi.mp hw).le (exp_pos _).le),base]
  rw [div_pow,one_pow]


theorem joint_abt_increment_density_step (n : ℕ) (x : ℝ) (y : Fin (n+2) → ℝ)
    (xp : 0 < x) (yp : ∀ i, 0 < y i) :
    jointABTIncrementDensity (n+1) (x,y) =
      ENNReal.ofReal (1/(x+y 0)) * jointABTIncrementDensity n (x+y 0,fun j => y j.succ) := by
  let a := x+y 0
  have ap : 0 < a := add_pos xp (yp 0)
  rw [jointABTIncrementDensity,jointABTIncrementDensity]
  have h1 : 0 < x ∧ ∀ i, 0 < y i := ⟨xp,yp⟩
  have h2 : 0 < x+y 0 ∧ ∀ j : Fin (n+1), 0 < y j.succ := ⟨ap,fun j => yp j.succ⟩
  simp only [Prod.fst,Prod.snd,if_pos h1,if_pos h2]
  rw [Fin.prod_univ_succ]
  have first : (univ : Finset (Fin (n+2))).filter (fun j => j.val < (0 : Fin (n+1)).val+1) =
      {0} := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Fin.val_zero,zero_add,Finset.mem_singleton]
    change j.val < 1 ↔ j = 0
    exact ⟨fun h => Fin.ext (show j.val = 0 by omega),fun h => by rw [h]; exact Nat.zero_lt_one⟩
  rw [first,sum_singleton,mul_assoc,one_div]
  congr 1
  congr 1
  · apply prod_congr rfl
    intro i _
    rw [sum_filter,sum_filter,Fin.sum_univ_succ]
    have h : (0 : Fin (n+2)).val < i.succ.val + 1 := by simp
    simp only [Fin.val_succ,Fin.val_zero,Nat.add_lt_add_iff_right,
      if_pos (show (0:ℕ) < i.val+1+1 by omega)]
    simp only [add_assoc]
  · rw [Fin.sum_univ_succ]
    simp only [add_assoc]

theorem joint_abt_increment_density_base (x : ℝ) (y : Fin 1 → ℝ)
    (xp : 0 < x) (yp : 0 < y 0) :
    jointABTIncrementDensity 0 (x,y) = ENNReal.ofReal (1/(x+y 0)^2) := by
  have h (i : Fin 1) : 0 < y i := by
    rw [show i = 0 from Fin.ext (Nat.eq_zero_of_le_zero (by omega))]
    exact yp
  rw [jointABTIncrementDensity,if_pos ⟨xp,h⟩]
  simp [one_div]

/-- ABT Lemma 7.1, parameter one: integration of the exact ordered
rate kernel gives the checked consecutive-increment density. -/
theorem joint_abt_ordered_rate_integral_eq_density (n : ℕ) (x : ℝ) (y : Fin (n+1) → ℝ)
    (xp : 0 < x) (yp : ∀ i, 0 < y i) :
    jointABTOrderedRateIntegral n x y = jointABTIncrementDensity n (x,y) := by
  induction n generalizing x with
  | zero =>
    rw [joint_abt_ordered_rate_base x y xp (yp 0),joint_abt_increment_density_base x y xp (yp 0)]
  | succ n ih =>
    rw [joint_abt_ordered_rate_step n x y xp yp,
      joint_abt_increment_density_step n x y xp yp,
      ih (x+y 0) (fun j => y j.succ) (add_pos xp (yp 0)) (fun j => yp j.succ)]


theorem joint_abt_increment_density_measurable (n : ℕ) :
    Measurable (jointABTIncrementDensity n) := by
  have E : jointABTIncrementDensity n =
      jointABTConsecutiveDensity n ∘ jointABTPositions (n+1) :=
    funext (joint_abt_increment_density_eq n)
  rw [E]
  exact (joint_abt_consecutive_density_measurable n).comp (joint_abt_positions_volume (n+1)).measurable

/-- Tested form of the rate integration: for any measurable nonnegative
position test, the fully reduced Palm integral is exactly its integral
against the consecutive-position density. -/
theorem joint_abt_ordered_rate_test_integral (n : ℕ)
    (f : (Fin (n+2) → ℝ) → ℝ≥0∞) (fm : Measurable f) :
    (∫⁻ z : ℝ × (Fin (n+1) → ℝ), ∫⁻ w : Fin (n+1) → ℝ,
      if 0 < z.1 ∧ (∀ i, 0 < z.2 i) then
        f (jointABTPositions (n+1) z) * jointABTOrderedRateIntegrand n z.1 z.2 w
      else 0) = ∫⁻ b, f b ∂volume.withDensity (jointABTConsecutiveDensity n) := by
  have hx (z : ℝ × (Fin (n+1) → ℝ)) :
      (∫⁻ w : Fin (n+1) → ℝ, if 0 < z.1 ∧ (∀ i, 0 < z.2 i) then
        f (jointABTPositions (n+1) z) * jointABTOrderedRateIntegrand n z.1 z.2 w
      else 0) = f (jointABTPositions (n+1) z) * jointABTIncrementDensity n z := by
    by_cases h : 0 < z.1 ∧ ∀ i, 0 < z.2 i
    · simp only [if_pos h]
      rw [lintegral_const_mul _ (joint_abt_ordered_rate_integrand_measurable n z.1 z.2)]
      exact congrArg (fun t => f (jointABTPositions (n+1) z)*t)
        (joint_abt_ordered_rate_integral_eq_density n z.1 z.2 h.1 h.2)
    · simp [jointABTIncrementDensity,h]
  simp_rw [hx]
  rw [← joint_abt_increment_density_pushforward,
    lintegral_map fm (joint_abt_positions_volume (n+1)).measurable]
  change _ = ∫⁻ z, (f ∘ jointABTPositions (n+1)) z ∂volume.withDensity (jointABTIncrementDensity n)
  rw [lintegral_withDensity_eq_lintegral_mul _ (joint_abt_increment_density_measurable n)
      (fm.comp (joint_abt_positions_volume (n+1)).measurable)]
  simp only [Pi.mul_apply,Function.comp_apply,mul_comm]

end
end Erdos708
