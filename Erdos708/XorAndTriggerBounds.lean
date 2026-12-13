import Erdos708.PairAndIsolation
import Erdos708.Partition
import Mathlib.Analysis.SpecialFunctions.Exp

namespace Erdos708
open Finset

variable {ι : Type*} [DecidableEq ι]

theorem xor_source_event_bound (p C Q E : ℝ)
    (hp : 0 ≤ p) (hC : C ≤ 1) (hQ : C^2 ≤ Q)
    (hE : E ≤ (1-C)^2+2*C*p) :
    (1-p+C)+(1-Q+E)/2 ≤ 2-p*(1-C) ∧
    (1-p+C)+(1-Q+E)/2 ≤ 2 := by
  have h := mul_nonneg hp (sub_nonneg.mpr hC)
  constructor <;> nlinarith only [hQ,hE,h]

theorem xor_low_load_residual (W P Q V : ℝ)
    (hp : P ≤ min W 2) (hq : Q ≤ 2*V) (hq' : Q ≤ 5/4)
    (source : P+Q/2 ≤ 2) :
    max (W-2) 0 - (W-P-Q/2) = P+Q/2-min W 2 ∧
    (2 ≤ W → max (W-2) 0 ≤ W-P-Q/2) ∧
    max (max (W-2) 0 - (W-P-Q/2)) 0 ≤
      (if W < 2 then max (min V (5/8)) 0 else 0) := by
  have e : max (W-2) 0 = W-min W 2 := by
    simp only [max_def,min_def]
    split_ifs <;> linarith
  rw [e]
  refine ⟨by ring,?_,?_⟩
  · intro h
    rw [min_eq_right h]
    linarith
  · by_cases h : W < 2
    · rw [if_pos h]
      apply max_le_max
      apply le_min <;> linarith
      exact le_rfl
    · rw [if_neg h,min_eq_right (le_of_not_gt h)]
      exact max_le (by linarith) le_rfl

theorem xor_core_price_split (d w : ℝ) (dp : 0 < d) (wp : 0 ≤ w) :
    w = max (w-d) 0 + d*min (w/d) 1 := by
  by_cases h : w ≤ d
  · rw [max_eq_right (sub_nonpos.mpr h),min_eq_left ((div_le_iff₀ dp).2 (by simpa using h))]
    field_simp
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h)),min_eq_right ((le_div_iff₀ dp).2 (by linarith))]
    ring

theorem integer_hinge_variance (S : Finset ι) (p : ι → ℝ) (N : ι → ℕ)
    (pos : ∀ i ∈ S, 0 ≤ p i) (mass : S.sum p = 1) :
    let m := ∑ i ∈ S, p i*(N i : ℝ)
    let v := ∑ i ∈ S, p i*((N i : ℝ)-m)^2
    let h := ∑ i ∈ S, p i*max ((N i : ℝ)-1) 0
    0 ≤ h-max (m-1) 0 ∧ h-max (m-1) 0 ≤ v/2 := by
  intro m v h
  have mn : 0 ≤ m := sum_nonneg fun i hi => mul_nonneg (pos i hi) (by positivity)
  have hn : 0 ≤ h := sum_nonneg fun i hi => mul_nonneg (pos i hi) (le_max_right _ _)
  have hm : m-1 ≤ h := by
    calc
      m-1 = ∑ i ∈ S, p i*((N i : ℝ)-1) := by
        simp only [mul_sub,mul_one,sum_sub_distrib,m,mass]
      _ ≤ h := sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (le_max_left _ _) (pos i hi)
  have sec : v = (∑ i ∈ S, p i*(N i : ℝ)^2)-m^2 := by
    calc
      v = ∑ i ∈ S, (p i*(N i : ℝ)^2 - 2*m*(p i*(N i : ℝ)) + m^2*p i) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,mass]; change _ - 2*m*m + m^2*1 = _; ring
  refine ⟨sub_nonneg.mpr (max_le hm hn),?_⟩
  have point (n : ℕ) : max ((n:ℝ)-1) 0 ≤ (n:ℝ)*((n:ℝ)-1)/2 := by
    rcases n with _|n
    · norm_num
    rcases n with _|n
    · norm_num
    have hn' : (2:ℝ) ≤ (n.succ.succ:ℕ) := by exact_mod_cast (show 2 ≤ n.succ.succ by omega)
    rw [max_eq_left (by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ (n.succ.succ:ℕ)- (1:ℝ) by linarith) (show 0 ≤ (n.succ.succ:ℕ)-(2:ℝ) by linarith)]
  have bound : h ≤ ((∑ i ∈ S, p i*(N i : ℝ)^2)-m)/2 := by
    calc
      h ≤ ∑ i ∈ S, p i*((N i : ℝ)*((N i : ℝ)-1)/2) :=
        sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (point (N i)) (pos i hi)
      _ = ∑ i ∈ S, (p i*(N i:ℝ)^2-p i*(N i:ℝ))*(1/2) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [← sum_mul,sum_sub_distrib]
        change _ = _ 
        ring
  rcases le_total m 1 with a|a
  · rw [max_eq_right (by linarith)]
    nlinarith only [sec,bound,mul_nonneg mn (sub_nonneg.mpr a)]
  rw [max_eq_left (by linarith)]
  rcases le_total m 2 with b|b
  · nlinarith only [sec,bound,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b)]
  · have point' (n : ℕ) : max ((n:ℝ)-1) 0 ≤ (n:ℝ)-1+((n:ℝ)-m)^2/2 := by
      cases n with
      | zero =>
        norm_num
        nlinarith [mul_nonneg (show 0 ≤ m-2 by linarith) (show 0 ≤ m+2 by linarith)]
      | succ n =>
        have hn' : (1:ℝ) ≤ (n.succ:ℕ) := by exact_mod_cast (Nat.succ_pos n)
        rw [max_eq_left (by linarith)]
        nlinarith [sq_nonneg ((n.succ:ℕ)-(m:ℝ))]
    have e : h ≤ m-1+v/2 := by
      calc
        h ≤ ∑ i ∈ S, p i*((N i:ℝ)-1+((N i:ℝ)-m)^2/2) :=
          sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (point' (N i)) (pos i hi)
        _ = ∑ i ∈ S, (p i*(N i:ℝ)-p i+(p i*((N i:ℝ)-m)^2)*(1/2)) :=
          sum_congr rfl fun i _ => by ring
        _ = _ := by
          rw [sum_add_distrib,sum_sub_distrib,← sum_mul,mass]
          change m-1+v*(1/2) = m-1+v/2
          ring
    linarith

theorem rooted_quadratic_indicator (a : ℝ) (n : ℕ) :
    2*a*(n:ℝ)-a^2*(n:ℝ)^2 ≤ (if n=0 then 0 else 1) := by
  by_cases h : n=0
  · simp [h]
  · rw [if_neg h]
    nlinarith [sq_nonneg (a*(n:ℝ)-1)]

theorem rooted_quadratic_optimum (T Q a : ℝ) (ht : 0 ≤ T) (hq : T ≤ Q) :
    let α := if Q=0 then 0 else T/Q
    0 ≤ α ∧ α ≤ 1 ∧
      2*α*T-α^2*Q = (if Q=0 then 0 else T^2/Q) ∧
      2*a*T-a^2*Q ≤ 2*α*T-α^2*Q := by
  intro α
  by_cases z : Q=0
  · have t : T=0 := by linarith
    simp [α,z,t]
  · have qp : 0 < Q := lt_of_le_of_ne (ht.trans hq) (Ne.symm z)
    dsimp [α]
    rw [if_neg z]
    refine ⟨div_nonneg ht qp.le,(div_le_iff₀ qp).2 (by simpa using hq),?_,?_⟩
    · rw [if_neg z]
      field_simp [z] <;> ring
    · have e : 2*(T/Q)*T-(T/Q)^2*Q-(2*a*T-a^2*Q) = Q*(a-T/Q)^2 := by
        field_simp
        ring
      nlinarith only [e,mul_nonneg qp.le (sq_nonneg (a-T/Q))]

theorem rooted_half_union_cost (i : ι) (D E : Finset ι) (x : ι → ℝ)
    (pos : ∀ j ∈ D ∪ E, 0 ≤ x j)
    (hd : D.sum x ≤ (1-x i)/2) (he : E.sum x ≤ (1-x i)/2)
    (hi : i ∉ D ∪ E) :
    (insert i (D ∪ E)).sum x ≤ 1 := by
  rw [sum_insert hi]
  have dis : Disjoint D (E \\ D) := disjoint_sdiff
  rw [← union_sdiff_self_eq_union,sum_union dis]
  have bd : (E \\ D).sum x ≤ E.sum x :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (fun j hj _ => pos j (mem_union_right _ hj))
  linarith

theorem rooted_outside_rank (S B : Finset ι) (w : ι → ℝ) (a : ℝ)
    (sub : S ⊆ B) (ap : 0 < a) (upper : ∀ i ∈ B, w i ≤ a)
    (over : 2 < B.sum w) :
    (2-S.sum w)/a < ((B \ S).card : ℝ) := by
  apply (div_lt_iff₀ ap).2
  have e := sum_sdiff (f := w) sub
  have bd : (B \ S).sum w ≤ ((B \ S).card : ℝ)*a := by
    calc
      _ ≤ ∑ _i ∈ B \ S, a := sum_le_sum fun i hi => upper i (mem_sdiff.mp hi).1
      _ = _ := by simp [nsmul_eq_mul]
  linarith

theorem mixed_single_unit_reserve (Y C D P correction : ℝ)
    (hC : C ≤ Y-D+P) (hP : max (Y-1) 0 ≤ P) (hc : correction ≤ P) :
    -(min Y 1-C)+correction ≤ 3*P-D := by
  have e : min Y 1 = Y-max (Y-1) 0 := by
    simp only [min_def,max_def]
    split_ifs <;> linarith
  linarith only [hC,hP,hc,e]

theorem mixed_reciprocal_reserve (Kf Kh m D T P N : ℝ)
    (ht : T ≤ Kf*m^2/2) (hp : P ≤ 3*Kh*m^2/2) (hn : N ≤ (1+Kh)*D) :
    T+P+N-2*D ≤ (Kf+3*Kh)*m^2/2-(1-Kh)*D := by
  linarith only [ht,hp,hn]

theorem rooted_scalar_obstruction_margins :
    (4:ℝ)*((1+1/100)*(9/10)-1+1/100^2) < 0 ∧
    (9/10:ℝ) < Real.sqrt ((9/10-2)^2+27/40) ∧
    (1/100:ℝ) < (3/4)^3*(6/5)^3/6 := by
  refine ⟨by norm_num,?_,by norm_num⟩
  have h := Real.sq_sqrt (show (0:ℝ) ≤ (9/10-2)^2+27/40 by norm_num)
  have n := Real.sqrt_nonneg ((9/10-2)^2+27/40 : ℝ)
  by_contra! a
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ (9/10:ℝ)+Real.sqrt ((9/10-2)^2+27/40) by linarith)]

theorem laminar_signed_reserve_margin :
    (1/384:ℝ)-6*(1/1000000) = 15589/6000000 ∧ 0 < (1/384:ℝ)-6*(1/1000000) := by
  norm_num

end Erdos708
