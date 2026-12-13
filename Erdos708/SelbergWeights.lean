import Erdos708.SelbergDiagonal
import Erdos708.ShortSieveCompletion
import Mathlib.NumberTheory.ArithmeticFunction

namespace Erdos708
open Finset
noncomputable section

open scoped ArithmeticFunction

def selbergG (R : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 R, (ArithmeticFunction.moebius k:ℝ)^2/(k.totient:ℝ)

def selbergWeight (R d : ℕ) : ℝ :=
  (d:ℝ)/selbergG R * ∑ k ∈ Icc 1 R,
    if d ∣ k then (ArithmeticFunction.moebius (k/d):ℝ)*
      (ArithmeticFunction.moebius k:ℝ)/(k.totient:ℝ) else 0

theorem selberg_mobius_divisor_sum (n : ℕ) :
    (∑ t ∈ n.divisors, (ArithmeticFunction.moebius t:ℝ)) =
      if n=1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
    ArithmeticFunction.moebius_mul_coe_zeta
  change (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
    (1 : ArithmeticFunction ℤ) n at h
  rw [ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.one_apply] at h
  exact_mod_cast h

theorem selberg_mobius_interval_sum (R k l : ℕ) (kp : 0 < k)
    (lp : 0 < l) (lr : l ≤ R) (kl : k ∣ l) :
    (∑ d ∈ Icc 1 R, if k ∣ d ∧ d ∣ l then
      (ArithmeticFunction.moebius (l/d):ℝ) else 0) = if k=l then 1 else 0 := by
  classical
  obtain ⟨n,rfl⟩ := kl
  have np : 0 < n := by
    by_contra h
    have z : n=0 := by omega
    simp [z] at lp
  let D := (Icc 1 R).filter (fun d => k ∣ d ∧ d ∣ k*n)
  have reindex : (∑ d ∈ D, (ArithmeticFunction.moebius (k*n/d):ℝ)) =
      ∑ t ∈ n.divisors, (ArithmeticFunction.moebius t:ℝ) := by
    symm
    apply sum_bij (fun t _ => k*n/t)
    · intro t ht
      have tn := Nat.dvd_of_mem_divisors ht
      have tl : t ∣ k*n := dvd_mul_of_dvd_right tn k
      have div := Nat.div_dvd_of_dvd tl
      have dp : 0 < k*n/t := Nat.pos_of_dvd_of_pos div lp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨dp,(Nat.div_le_self _ _).trans lr⟩,
        by rw [Nat.mul_div_assoc k tn]; exact dvd_mul_right _ _,div⟩
    · intro t ht u hu eq
      have tl : t ∣ k*n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors ht) k
      have ul : u ∣ k*n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors hu) k
      calc
        t = k*n/(k*n/t) := (Nat.div_div_self tl lp.ne').symm
        _ = k*n/(k*n/u) := by rw [eq]
        _ = u := Nat.div_div_self ul lp.ne'
    · intro d hd
      obtain ⟨_,kd,dl⟩ := mem_filter.mp hd
      obtain ⟨e,rfl⟩ := kd
      have en : e ∣ n := by
        obtain ⟨j,ej⟩ := dl
        refine ⟨j,?_⟩
        apply Nat.eq_of_mul_eq_mul_left kp
        simpa [mul_assoc] using ej
      have tdiv := Nat.div_dvd_of_dvd en
      refine ⟨n/e,Nat.mem_divisors.mpr ⟨tdiv,np.ne'⟩,?_⟩
      rw [Nat.mul_div_assoc k tdiv,Nat.div_div_self en np.ne']
    · intro t ht
      have tl : t ∣ k*n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_divisors ht) k
      rw [Nat.div_div_self tl lp.ne']
  rw [← sum_filter]
  change (∑ d ∈ D, _) = _
  rw [reindex,selberg_mobius_divisor_sum]
  have iff : k=k*n ↔ n=1 := by
    constructor
    · intro e
      apply Nat.eq_of_mul_eq_mul_left kp
      simpa using e.symm
    · intro e
      simp [e]
  by_cases hn : n=1
  · rw [if_pos hn,if_pos (iff.mpr hn)]
  · rw [if_neg hn,if_neg (fun e => hn (iff.mp e))]

theorem selbergG_pos (R : ℕ) (h : 1 ≤ R) : 0 < selbergG R := by
  unfold selbergG
  apply sum_pos'
  · intro k hk
    positivity
  · refine ⟨1,mem_Icc.mpr ⟨le_rfl,h⟩,?_⟩
    simp [ArithmeticFunction.moebius_apply_one]

theorem selbergWeight_one (R : ℕ) (h : 1 ≤ R) :
    selbergWeight R 1=1 := by
  have gp := selbergG_pos R h
  unfold selbergWeight
  simp only [Nat.cast_one,one_dvd,if_true,Nat.div_one]
  have eq : (∑ k ∈ Icc 1 R, (ArithmeticFunction.moebius k:ℝ)*
      (ArithmeticFunction.moebius k:ℝ)/(k.totient:ℝ))=selbergG R := by
    unfold selbergG
    simp only [pow_two]
  rw [eq]
  field_simp [gp.ne']

theorem selbergWeight_abs_le (R d : ℕ) (h : 1 ≤ R) :
    |selbergWeight R d| ≤ (d:ℝ) := by
  have gp := selbergG_pos R h
  unfold selbergWeight
  rw [abs_mul,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) gp.le)]
  have bd : |∑ k ∈ Icc 1 R, if d ∣ k then
      (ArithmeticFunction.moebius (k/d):ℝ)*(ArithmeticFunction.moebius k:ℝ)/(k.totient:ℝ) else 0| ≤ selbergG R := by
    apply (abs_sum_le_sum_abs _ _).trans
    unfold selbergG
    apply sum_le_sum
    intro k hk
    by_cases dk : d ∣ k
    · rw [if_pos dk,abs_div,abs_of_nonneg (show 0 ≤ (k.totient:ℝ) from Nat.cast_nonneg _),abs_mul]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      rcases ArithmeticFunction.moebius_eq_or k with z|o|m
      · simp [z]
      · have b : |(ArithmeticFunction.moebius (k/d):ℝ)| ≤ 1 := by
          have hb : |ArithmeticFunction.moebius (k/d)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
          exact_mod_cast hb
        simpa [o] using b
      · have b : |(ArithmeticFunction.moebius (k/d):ℝ)| ≤ 1 := by
          have hb : |ArithmeticFunction.moebius (k/d)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
          exact_mod_cast hb
        simpa [m] using b
    · rw [if_neg dk,abs_zero]
      positivity
  calc
    _ ≤ (d:ℝ)/selbergG R*selbergG R :=
      mul_le_mul_of_nonneg_left bd (div_nonneg (Nat.cast_nonneg _) gp.le)
    _ = (d:ℝ) := div_mul_cancel₀ _ gp.ne'

theorem selbergWeight_inversion (R k : ℕ) (h : 1 ≤ R) (hk : k ∈ Icc 1 R) :
    (∑ d ∈ Icc 1 R, if k ∣ d then selbergWeight R d/(d:ℝ) else 0) =
      (ArithmeticFunction.moebius k:ℝ)/(selbergG R*(k.totient:ℝ)) := by
  classical
  let D := Icc 1 R
  have gp := selbergG_pos R h
  have term (d : ℕ) (hd : d ∈ D) : (if k ∣ d then selbergWeight R d/(d:ℝ) else 0) =
      ∑ l ∈ D, if k ∣ d ∧ d ∣ l then
        (ArithmeticFunction.moebius (l/d):ℝ)*
          ((ArithmeticFunction.moebius l:ℝ)/(selbergG R*(l.totient:ℝ))) else 0 := by
    have dp : (0:ℝ)<d := by exact_mod_cast (mem_Icc.mp hd).1
    by_cases kd : k ∣ d
    · rw [if_pos kd]
      unfold selbergWeight
      have norm : ((d:ℝ)/selbergG R*(∑ l ∈ D, if d ∣ l then
          (ArithmeticFunction.moebius (l/d):ℝ)*(ArithmeticFunction.moebius l:ℝ)/(l.totient:ℝ) else 0))/(d:ℝ) =
          (1/selbergG R)*(∑ l ∈ D, if d ∣ l then
          (ArithmeticFunction.moebius (l/d):ℝ)*(ArithmeticFunction.moebius l:ℝ)/(l.totient:ℝ) else 0) := by
        field_simp [dp.ne',gp.ne'] <;> ring
      change _ = _
      rw [show Icc 1 R=D from rfl,norm,mul_sum]
      apply sum_congr rfl
      intro l hl
      by_cases dl : d ∣ l <;> simp [kd,dl] <;> ring
    · simp [kd]
  change (∑ d ∈ D, _) = _
  rw [sum_congr rfl term,sum_comm]
  have point (l : ℕ) (hl : l ∈ D) :
      (∑ d ∈ D, if k ∣ d ∧ d ∣ l then
        (ArithmeticFunction.moebius (l/d):ℝ)*
          ((ArithmeticFunction.moebius l:ℝ)/(selbergG R*(l.totient:ℝ))) else 0) =
      if k=l then (ArithmeticFunction.moebius l:ℝ)/(selbergG R*(l.totient:ℝ)) else 0 := by
    have eq : (∑ d ∈ D, if k ∣ d ∧ d ∣ l then
        (ArithmeticFunction.moebius (l/d):ℝ)*
          ((ArithmeticFunction.moebius l:ℝ)/(selbergG R*(l.totient:ℝ))) else 0) =
        (∑ d ∈ D, if k ∣ d ∧ d ∣ l then (ArithmeticFunction.moebius (l/d):ℝ) else 0)*
          ((ArithmeticFunction.moebius l:ℝ)/(selbergG R*(l.totient:ℝ))) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro d _
      split <;> simp_all
    rw [eq]
    by_cases kl : k ∣ l
    · rw [selberg_mobius_interval_sum R k l (mem_Icc.mp hk).1
        (mem_Icc.mp hl).1 (mem_Icc.mp hl).2 kl]
      split <;> simp_all
    · have z : (∑ d ∈ D, if k ∣ d ∧ d ∣ l then (ArithmeticFunction.moebius (l/d):ℝ) else 0)=0 := by
        apply sum_eq_zero
        intro d _
        exact if_neg (fun h => kl (h.1.trans h.2))
      have ne : k ≠ l := fun e => kl (by rw [e])
      rw [z,zero_mul,if_neg ne]
  rw [sum_congr rfl point]
  simp [D,hk,eq_comm]

theorem selberg_explicit_quadratic_value (R : ℕ) (h : 1 ≤ R) :
    (∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R,
      selbergWeight R d*selbergWeight R e/((d.lcm e:ℕ):ℝ))=1/selbergG R := by
  rw [selberg_quadratic_diagonal]
  exact selberg_normalized_diagonal_value (Icc 1 R)
    (fun k => (ArithmeticFunction.moebius k:ℝ))
    (fun k => ∑ d ∈ Icc 1 R, if k ∣ d then selbergWeight R d/(d:ℝ) else 0)
    (selbergG R) (selbergG_pos R h)
    (fun k hk => by exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hk).1)
    rfl (fun k hk => selbergWeight_inversion R k h hk)

theorem selberg_explicit_upper (s H R : ℕ) (P : Finset ℕ)
    (h : 1 ≤ R) (support : ∀ d ∈ Icc 2 R, ∃ p ∈ P, p ∣ d) :
    ((siftRows (window s H) P).card:ℝ) ≤ (H:ℝ)/selbergG R+(R:ℝ)^4 := by
  have bd := selberg_square_upper s H R P (selbergWeight R) h
    (selbergWeight_one R h) support (fun d _ => selbergWeight_abs_le R d h)
  rw [selberg_explicit_quadratic_value R h] at bd
  simpa [div_eq_mul_inv] using bd

end
end Erdos708
