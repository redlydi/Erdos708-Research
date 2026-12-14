import Erdos708.AnchorBank
import Erdos708.AnchorFamilies
import Erdos708.PrimeLog
import Erdos708.SelbergDiagonal
import Erdos708.ShortSieveCompletion
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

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

private theorem selberg_Icc_succ (N : ℕ) :
    Icc 1 (N+1) = insert (N+1) (Icc 1 N) := by
  ext k
  simp only [mem_Icc,mem_insert]
  omega

private theorem selberg_harmonic_log (N : ℕ) :
    Real.log ((N:ℝ)+1) ≤ ∑ n ∈ Icc 1 N, 1/(n:ℝ) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [selberg_Icc_succ,
      sum_insert (by intro h; have h' := (mem_Icc.mp h).2; omega)]
    have pp : 0 < (N:ℝ)+1 := by positivity
    have qq : 0 < (N:ℝ)+2 := by positivity
    have bd := Real.log_le_sub_one_of_pos (div_pos qq pp)
    rw [Real.log_div qq.ne' pp.ne'] at bd
    have e : ((N:ℝ)+2)/((N:ℝ)+1)-1=1/((N:ℝ)+1) := by
      field_simp [pp.ne'] <;> ring
    rw [e] at bd
    push_cast
    have eq : (N:ℝ)+1+1=(N:ℝ)+2 := by ring
    rw [eq]
    linarith only [ih,bd]

private theorem selberg_square_reciprocal_bound (N : ℕ) :
    (∑ b ∈ Icc 1 N, 1/(b:ℝ)^2) ≤ 2-1/(N:ℝ) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [selberg_Icc_succ,
      sum_insert (by intro h; have h' := (mem_Icc.mp h).2; omega)]
    by_cases h : N=0
    · subst N
      norm_num
    · have pp : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have qq : 0 < (N:ℝ)+1 := by positivity
      have eq : 1/(N:ℝ)-1/((N:ℝ)+1)=1/((N:ℝ)*((N:ℝ)+1)) := by
        field_simp [pp.ne',qq.ne'] <;> ring
      have bd : 1/((N:ℝ)+1)^2 ≤ 1/(N:ℝ)-1/((N:ℝ)+1) := by
        rw [eq]
        apply (div_le_div_iff₀ (by positivity : 0 < ((N:ℝ)+1)^2)
          (mul_pos pp qq)).mpr
        nlinarith only [pp]
      push_cast
      linarith only [ih,bd]

/-- Anchor-family report §2, equation (2): an explicit logarithmic lower
bound for the Selberg normalizer via squarefree decomposition. -/
theorem selbergG_log_lower (R : ℕ) (h : 1 ≤ R) :
    Real.log ((R:ℝ)+1) ≤ 2*selbergG R := by
  classical
  let D := Icc 1 R
  let f := fun a : ℕ => (ArithmeticFunction.moebius a:ℝ)^2/(a.totient:ℝ)
  let w := fun b : ℕ => 1/(b:ℝ)^2
  have fn (a : ℕ) : 0 ≤ f a := by dsimp [f]; positivity
  have wn (b : ℕ) : 0 ≤ w b := by dsimp [w]; positivity
  have nn (b a n : ℕ) : 0 ≤ (if b^2*a=n then w b*f a else 0) := by
    split
    · exact mul_nonneg (wn _) (fn _)
    · exact le_rfl
  have point (n : ℕ) (hn : n ∈ D) :
      1/(n:ℝ) ≤ ∑ b ∈ D, ∑ a ∈ D, if b^2*a=n then w b*f a else 0 := by
    have np : 0 < n := (mem_Icc.mp hn).1
    obtain ⟨a,b,ap,bp,e,sq⟩ := Nat.sq_mul_squarefree_of_pos np
    have ad : a ∣ n := ⟨b^2,by rw [← e]; ring⟩
    have bd : b ∣ n := ⟨b*a,by rw [← e]; ring⟩
    have ha : a ∈ D := mem_Icc.mpr ⟨ap,(Nat.le_of_dvd np ad).trans (mem_Icc.mp hn).2⟩
    have hb : b ∈ D := mem_Icc.mpr ⟨bp,(Nat.le_of_dvd np bd).trans (mem_Icc.mp hn).2⟩
    have arp : 0 < (a:ℝ) := by exact_mod_cast ap
    have brp : 0 < (b:ℝ) := by exact_mod_cast bp
    have tp : 0 < (a.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr ap
    have mu : (ArithmeticFunction.moebius a:ℝ)^2=1 := by
      exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree sq
    have fbd : 1/(a:ℝ) ≤ f a := by
      dsimp [f]
      rw [mu]
      apply (div_le_div_iff₀ arp tp).mpr
      simpa only [one_mul] using (show (a.totient:ℝ) ≤ a by exact_mod_cast Nat.totient_le a)
    have cast_e : (b:ℝ)^2*(a:ℝ)=(n:ℝ) := by exact_mod_cast e
    have splitrec : 1/(n:ℝ)=w b*(1/(a:ℝ)) := by
      dsimp [w]
      rw [← cast_e]
      field_simp [arp.ne',brp.ne'] <;> ring
    calc
      1/(n:ℝ)=w b*(1/(a:ℝ)) := splitrec
      _ ≤ w b*f a := mul_le_mul_of_nonneg_left fbd (wn b)
      _ = (if b^2*a=n then w b*f a else 0) := by rw [if_pos e]
      _ ≤ ∑ a' ∈ D, if b^2*a'=n then w b*f a' else 0 :=
        single_le_sum (fun a' _ => nn b a' n) ha
      _ ≤ ∑ b' ∈ D, ∑ a' ∈ D, if b'^2*a'=n then w b'*f a' else 0 :=
        single_le_sum (fun b' _ => sum_nonneg fun a' _ => nn b' a' n) hb
  have inner (b a : ℕ) :
      (∑ n ∈ D, if b^2*a=n then w b*f a else 0) ≤ w b*f a := by
    by_cases hd : b^2*a ∈ D
    · rw [sum_eq_single (b^2*a)]
      · simp
      · intro n _ hn
        rw [if_neg (Ne.symm hn)]
      · intro hn
        exact (hn hd).elim
    · have z : (∑ n ∈ D, if b^2*a=n then w b*f a else 0)=0 := by
        apply sum_eq_zero
        intro n hn
        apply if_neg
        intro e
        exact hd (by rw [e]; exact hn)
      rw [z]
      exact mul_nonneg (wn b) (fn a)
  have ws : (∑ b ∈ D, w b) ≤ 2 := by
    have q := selberg_square_reciprocal_bound R
    have z : 0 ≤ (1:ℝ)/(R:ℝ) := by positivity
    change (∑ b ∈ D, w b) ≤ 2-1/(R:ℝ) at q
    linarith only [q,z]
  calc
    Real.log ((R:ℝ)+1) ≤ ∑ n ∈ D, 1/(n:ℝ) := selberg_harmonic_log R
    _ ≤ ∑ n ∈ D, ∑ b ∈ D, ∑ a ∈ D,
        if b^2*a=n then w b*f a else 0 := sum_le_sum point
    _ = ∑ b ∈ D, ∑ a ∈ D, ∑ n ∈ D,
        if b^2*a=n then w b*f a else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      rw [sum_comm]
    _ ≤ ∑ b ∈ D, ∑ a ∈ D, w b*f a :=
      sum_le_sum fun b _ => sum_le_sum fun a _ => inner b a
    _ = (∑ b ∈ D, w b)*(∑ a ∈ D, f a) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro b _
      rw [mul_sum]
    _ ≤ 2*selbergG R := by
      change (∑ b ∈ D, w b)*selbergG R ≤ 2*selbergG R
      exact mul_le_mul_of_nonneg_right ws (selbergG_pos R h).le

/-- Anchor-family report §2, equation (2): uniform short-window estimate
with an explicit constant before the Mertens product comparison. -/
theorem selberg_uniform_short_window (s H U : ℕ) (hu : 2 ≤ U)
    (hH : U ≤ H) (P : Finset ℕ)
    (primes : ∀ p : ℕ, p.Prime → p ≤ U → p ∈ P) :
    ((siftRows (window s H) P).card:ℝ) ≤ 24*(H:ℝ)/Real.log (U:ℝ) := by
  classical
  have ex : ∃ k : ℕ, U < (k+1)^8 := by
    have q : U+1 ≤ (U+1)^8 :=
      Nat.le_of_dvd (by positivity) ⟨(U+1)^7,by ring⟩
    exact ⟨U,(Nat.lt_succ_self U).trans_le q⟩
  let R := Nat.find ex
  have nxt : U < (R+1)^8 := Nat.find_spec ex
  have rp : 1 ≤ R := by
    by_contra h
    have z : R=0 := by omega
    rw [z] at nxt
    norm_num at nxt
    omega
  have powU : R^8 ≤ U := by
    have q := Nat.find_min ex (show R-1 < Nat.find ex by change R-1<R; omega)
    change ¬ U < (R-1+1)^8 at q
    rw [show R-1+1=R by omega] at q
    omega
  have rpos : 0 < R := rp
  have ru : R ≤ U :=
    (Nat.le_of_dvd (by positivity : 0 < R^8) ⟨R^7,by ring⟩).trans powU
  have support : ∀ d ∈ Icc 2 R, ∃ p ∈ P, p ∣ d := by
    intro d hd
    have hd' := mem_Icc.mp hd
    have pd : d.minFac ∣ d := Nat.minFac_dvd d
    exact ⟨d.minFac,primes _ (Nat.minFac_prime (by omega))
      ((Nat.le_of_dvd (by omega : 0<d) pd).trans (hd'.2.trans ru)),pd⟩
  have lu : 0 < Real.log (U:ℝ) := Real.log_pos (by exact_mod_cast (show 1<U by omega))
  have ur : 0 < (U:ℝ) := by exact_mod_cast (show 0<U by omega)
  have rreal : 0 < (R:ℝ) := by exact_mod_cast rpos
  have logbd : Real.log (U:ℝ) ≤ 8*Real.log ((R:ℝ)+1) := by
    have e : (U:ℝ) ≤ ((R:ℝ)+1)^8 := by exact_mod_cast nxt.le
    have b := Real.log_le_log ur e
    rw [Real.log_pow] at b
    norm_num at b
    exact b
  have gbd := selbergG_log_lower R rp
  have gp := selbergG_pos R rp
  have gl : Real.log (U:ℝ) ≤ 16*selbergG R := by linarith only [logbd,gbd]
  have main : (H:ℝ)/selbergG R ≤ 16*(H:ℝ)/Real.log (U:ℝ) := by
    apply (div_le_div_iff₀ gp lu).mpr
    nlinarith only [mul_le_mul_of_nonneg_left gl (Nat.cast_nonneg H : (0:ℝ) ≤ H)]
  have logR := Real.log_le_sub_one_of_pos (show 0 < (R:ℝ)+1 by positivity)
  have lr : Real.log (U:ℝ) ≤ 8*(R:ℝ) := by linarith only [logR,logbd]
  have pow5 : R^5 ≤ R^8 := Nat.le_of_dvd (by positivity) ⟨R^3,by ring⟩
  have ph : (R:ℝ)^5 ≤ (H:ℝ) := by exact_mod_cast pow5.trans (powU.trans hH)
  have err : (R:ℝ)^4 ≤ 8*(H:ℝ)/Real.log (U:ℝ) := by
    apply (le_div_iff₀ lu).mpr
    calc
      (R:ℝ)^4*Real.log (U:ℝ) ≤ (R:ℝ)^4*(8*(R:ℝ)) :=
        mul_le_mul_of_nonneg_left lr (by positivity)
      _ = 8*(R:ℝ)^5 := by ring
      _ ≤ 8*(H:ℝ) := by linarith only [ph]
  calc
    _ ≤ (H:ℝ)/selbergG R+(R:ℝ)^4 := selberg_explicit_upper s H R P rp support
    _ ≤ 16*(H:ℝ)/Real.log (U:ℝ)+8*(H:ℝ)/Real.log (U:ℝ) := add_le_add main err
    _ = 24*(H:ℝ)/Real.log (U:ℝ) := by ring

/-- The short Selberg upper bound applies to real quotient windows,
uniformly in both endpoints, with no integrality assumption on U. -/
theorem selberg_real_short_window (z H U : ℝ) (zp : 0 ≤ z)
    (hu : 2 ≤ U) (hH : U ≤ H) (P : Finset ℕ)
    (primes : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ U → p ∈ P) :
    ((siftRows (Ioc ⌊z⌋₊ ⌊z+H⌋₊) P).card:ℝ) ≤ 72*H/Real.log U := by
  let u := ⌊U⌋₊
  let M := ⌊z+H⌋₊ - ⌊z⌋₊
  have u2 : 2 ≤ u := Nat.le_floor (by simpa using hu)
  have up : (u:ℝ) ≤ U := Nat.floor_le (by linarith)
  have le := Nat.floor_mono (show z ≤ z+H by linarith)
  have um : u ≤ M := by
    have q : u+⌊z⌋₊ ≤ ⌊z+H⌋₊ := Nat.le_floor (by
      push_cast
      linarith [Nat.floor_le zp])
    dsimp [M]
    omega
  have w : window ⌊z⌋₊ M = Ioc ⌊z⌋₊ ⌊z+H⌋₊ := by
    unfold window M
    rw [Nat.add_sub_of_le le]
  have mb : (M:ℝ) ≤ H+1 := by
    rw [show (M:ℝ) = (⌊z+H⌋₊:ℝ)-⌊z⌋₊ from Nat.cast_sub le]
    linarith [Nat.floor_le (show 0 ≤ z+H by linarith),Nat.lt_floor_add_one z]
  have ur : (2:ℝ) ≤ u := by exact_mod_cast u2
  have uu : U ≤ (u:ℝ)^2 := by
    have q : U < (u:ℝ)+1 := Nat.lt_floor_add_one U
    nlinarith only [q,ur,mul_nonneg (show 0 ≤ (u:ℝ)-2 by linarith)
      (show 0 ≤ (u:ℝ) by linarith)]
  have lu : 0 < Real.log (u:ℝ) := Real.log_pos (by linarith)
  have lU : 0 < Real.log U := Real.log_pos (by linarith)
  have ll := Real.log_le_log (show 0 < U by linarith) uu
  rw [Real.log_pow] at ll
  norm_num at ll
  have bd := selberg_uniform_short_window ⌊z⌋₊ M u u2 um P
    (fun p hp hpu => primes p hp ((Nat.cast_le.mpr hpu).trans up))
  rw [w] at bd
  calc
    _ ≤ 24*(M:ℝ)/Real.log (u:ℝ) := bd
    _ ≤ 36*H/Real.log (u:ℝ) := by
      exact div_le_div_of_nonneg_right (by linarith) lu.le
    _ ≤ 72*H/Real.log U := by
      apply (div_le_div_iff₀ lu lU).mpr
      nlinarith only [mul_le_mul_of_nonneg_left ll (show 0 ≤ 36*H by linarith)]


/-- The original uniform short-window bound (2), with the full
small-prime product and an absolute constant, also for real cutoffs. -/
theorem selberg_short_window_mertens :
    ∃ C : ℝ, 0 < C ∧ ∀ (z H U : ℝ), 0 ≤ z → 2 ≤ U → U ≤ H →
      ((siftRows (Ioc ⌊z⌋₊ ⌊z+H⌋₊) (primesTo ⌊U⌋₊)).card:ℝ) ≤
        C*H*(∏ p ∈ primesTo ⌊U⌋₊, (1-1/(p:ℝ))) := by
  let K := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
  refine ⟨72*K,by dsimp [K]; positivity,?_⟩
  intro z H U zp hu hH
  let u := ⌊U⌋₊
  have u2 : 2 ≤ u := Nat.le_floor (by simpa using hu)
  have up : (u:ℝ) ≤ U := Nat.floor_le (by linarith)
  have lu : 0 < Real.log (u:ℝ) := Real.log_pos
    (by exact_mod_cast (show 1<u by omega))
  have lU : 0 < Real.log U := Real.log_pos (by linarith)
  have ll := Real.log_le_log (show 0 < (u:ℝ) by positivity) up
  have bd := selberg_real_short_window z H U zp hu hH (primesTo u)
    (fun p hp hpu => mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hpu)),hp⟩)
  have m := prime_mertens_product_lower u u2
  change 1/Real.log (u:ℝ) ≤ K*(∏ p ∈ primesTo u,(1-1/(p:ℝ))) at m
  have e := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) lu ll
  have h := mul_le_mul_of_nonneg_left (e.trans m) (show 0 ≤ 72*H by linarith)
  calc
    _ ≤ 72*H/Real.log U := bd
    _ ≤ _ := by
      calc
        _ = (72*H)*(1/Real.log U) := by ring
        _ ≤ (72*H)*(K*(∏ p ∈ primesTo u,(1-1/(p:ℝ)))) := h
        _ = _ := by ring


private def anchorSiftedMoment (E Q : Finset ℕ) (d k : ℕ) : ℝ :=
  ∑ b∈E, if d∣b then falling k (saturationLoad Q b) else 0

private theorem anchor_sifted_moment_step (E Q : Finset ℕ) (d k : ℕ)
    (cd : ∀ q∈Q, Nat.Coprime d q) :
    anchorSiftedMoment E Q d (k+1)=
      ∑ q∈Q,anchorSiftedMoment E (Q.erase q) (d*q) k := by
  have expand (b : ℕ) :
      (if d∣b then falling (k+1) (saturationLoad Q b) else 0)=
        ∑ q∈Q,if d*q∣b then falling k (saturationLoad (Q.erase q) b) else 0 := by
    rw [falling]
    by_cases h : d∣b
    · rw [if_pos h]
      conv_lhs => lhs; unfold saturationLoad
      rw [sum_mul]
      refine sum_congr rfl fun q hq=>?_
      by_cases qb : q∣b
      · have eq : saturationLoad Q b=1+saturationLoad (Q.erase q) b := by
          unfold saturationLoad
          rw [← add_sum_erase Q _ hq,if_pos qb]
        rw [if_pos qb,if_pos ((cd q hq).mul_dvd_of_dvd_of_dvd h qb),one_mul,eq,add_sub_cancel_left]
      · have no : ¬d*q∣b := fun dv=>qb ((dvd_mul_left q d).trans dv)
        rw [if_neg qb,if_neg no,zero_mul]
    · rw [if_neg h]
      exact (sum_eq_zero fun q _=>if_neg fun dv=>h ((dvd_mul_right d q).trans dv)).symm
  unfold anchorSiftedMoment
  simp_rw [expand]
  exact sum_comm

private def anchorShortConstant : ℝ :=
  24*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)

private theorem anchor_short_constant_pos : 0<anchorShortConstant := by
  unfold anchorShortConstant
  positivity

private theorem anchor_sifted_prefix_bound (H U d : ℕ) (E Q : Finset ℕ)
    (hu : 2≤U) (dp : 0<d)
    (es : E⊆siftRows (window 0 H) (primesTo U))
    (qp : ∀ q∈Q,q.Prime ∧ U<q)
    (cd : ∀ q∈Q,Nat.Coprime d q)
    (room : ∀ b∈E,d∣b → 1≤(Q.filter (·∣b)).card) :
    anchorSiftedMoment E Q d 0 ≤
      anchorShortConstant*(H:ℝ)*(∏ p∈primesTo U,(1-1/(p:ℝ)))/(d:ℝ) := by
  classical
  let P := primesTo U
  let S := E.filter (d∣·)
  let V := ∏ p∈P,(1-1/(p:ℝ))
  have pp (p : ℕ) (hp : p∈P) : p.Prime := (mem_filter.mp hp).2
  have vp : 0≤V := by
    apply prod_nonneg
    intro p hp
    have r : (2:ℝ)≤p := by exact_mod_cast (pp p hp).two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have eq : anchorSiftedMoment E Q d 0=(S.card:ℝ) := by
    simp [anchorSiftedMoment,falling,sum_boole,S]
  rw [eq]
  change (S.card:ℝ)≤anchorShortConstant*(H:ℝ)*V/(d:ℝ)
  by_cases hn : S.Nonempty
  · obtain ⟨b,hb⟩ := hn
    obtain ⟨be,dv⟩ := mem_filter.mp hb
    have bb := es be
    have bw : b∈window 0 H := (mem_filter.mp bb).1
    have bc : 0<b ∧ b≤H := by simpa [window] using bw
    obtain ⟨q,hq⟩ := card_pos.mp (room b be dv)
    obtain ⟨qQ,qb⟩ := mem_filter.mp hq
    have dqb := (cd q qQ).mul_dvd_of_dvd_of_dvd dv qb
    have qlen : U≤H/d := by
      apply (Nat.le_div_iff_mul_le dp).mpr
      have h := (Nat.mul_le_mul_left d (qp q qQ).2.le).trans
        ((Nat.le_of_dvd bc.1 dqb).trans bc.2)
      simpa [mul_comm] using h
    have free (p : ℕ) (hp : p∈P) : ¬p∣d :=
      fun hd=>(mem_filter.mp bb).2 p hp (hd.trans dv)
    have sub : S⊆(window 0 H).filter (fun b=>1*d∣b ∧
        ∀ p∈P,¬p∣b/1) := by
      intro a ha
      obtain ⟨ae,da⟩ := mem_filter.mp ha
      obtain ⟨aw,clean⟩ := mem_filter.mp (es ae)
      exact mem_filter.mpr ⟨aw,by simpa using And.intro da clean⟩
    have ce := anchor_exact_profile_quotient 0 H 1 d P one_pos dp pp free
    simp only [one_mul,Nat.div_one,Nat.zero_div,zero_add] at ce
    have c : (S.card:ℝ)≤((siftRows (window 0 (H/d)) P).card:ℝ) := by
      have h := card_le_card sub
      change S.card≤((window 0 H).filter (fun b=>1*d∣b ∧
        ∀ p∈P,¬p∣b/1)).card at h
      simp only [one_mul,Nat.div_one] at h
      rw [ce] at h
      have hh : S.card≤(siftRows (window 0 (H/d)) P).card := by
        simpa only [window,zero_add] using h
      exact_mod_cast hh
    have bd := selberg_uniform_short_window 0 (H/d) U hu qlen P
      (fun p hp hpu=>mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hpu),hp⟩)
    have m := prime_mertens_product_lower U hu
    have hd : ((H/d:ℕ):ℝ)≤(H:ℝ)/(d:ℝ) := by
      apply (le_div_iff₀ (by exact_mod_cast dp : (0:ℝ)<d)).mpr
      exact_mod_cast Nat.div_mul_le_self H d
    let K := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    change 1/Real.log (U:ℝ)≤K*V at m
    calc
      _ ≤ 24*((H/d:ℕ):ℝ)/Real.log (U:ℝ) := c.trans bd
      _ = (24*((H/d:ℕ):ℝ))*(1/Real.log (U:ℝ)) := by ring
      _ ≤ (24*((H/d:ℕ):ℝ))*(K*V) := mul_le_mul_of_nonneg_left m (by positivity)
      _ ≤ (24*((H:ℝ)/(d:ℝ)))*(K*V) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by norm_num))
          (mul_nonneg (by dsimp [K]; positivity) vp)
      _ = _ := by unfold anchorShortConstant; dsimp [K]; ring
  · have e : S=∅ := not_nonempty_iff_eq_empty.mp hn
    rw [e,card_empty,Nat.cast_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg anchor_short_constant_pos.le (Nat.cast_nonneg _)) vp)
      (Nat.cast_nonneg _)

private theorem anchor_sifted_moment_bound (H U d k : ℕ) (E Q : Finset ℕ)
    (hu : 2≤U) (dp : 0<d)
    (es : E⊆siftRows (window 0 H) (primesTo U))
    (qp : ∀ q∈Q,q.Prime ∧ U<q)
    (cd : ∀ q∈Q,Nat.Coprime d q)
    (room : ∀ b∈E,d∣b → k+1≤(Q.filter (·∣b)).card) :
    anchorSiftedMoment E Q d k ≤
      anchorShortConstant*(H:ℝ)*(∏ p∈primesTo U,(1-1/(p:ℝ)))*
        (reciprocalMass Q)^k/(d:ℝ) := by
  induction k generalizing d Q with
  | zero =>
    simpa only [pow_zero,mul_one] using anchor_sifted_prefix_bound H U d E Q hu dp es qp cd room
  | succ k ih =>
    let K := anchorShortConstant*(H:ℝ)*(∏ p∈primesTo U,(1-1/(p:ℝ)))
    have kn : 0≤K := by
      apply mul_nonneg (mul_nonneg anchor_short_constant_pos.le (Nat.cast_nonneg _))
      apply prod_nonneg
      intro p hp
      have q : (2:ℝ)≤p := by exact_mod_cast (mem_filter.mp hp).2.two_le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
    have masspos (S : Finset ℕ) : 0≤reciprocalMass S := sum_nonneg fun _ _=>by positivity
    have step (q : ℕ) (hq : q∈Q) :
        anchorSiftedMoment E (Q.erase q) (d*q) k≤
          K*(reciprocalMass Q)^k/((d*q:ℕ):ℝ) := by
      have sub := erase_subset q Q
      have cop (p : ℕ) (hp : p∈Q.erase q) : Nat.Coprime (d*q) p :=
        Nat.coprime_mul_iff_left.mpr ⟨cd p (sub hp),
          (Nat.coprime_primes (qp q hq).1 (qp p (sub hp)).1).mpr
            (Ne.symm (mem_erase.mp hp).1)⟩
      have rm (b : ℕ) (hb : b∈E) (dv : d*q∣b) :
          k+1≤((Q.erase q).filter (·∣b)).card := by
        have qb : q∣b := (dvd_mul_left q d).trans dv
        have bd := room b hb ((dvd_mul_right d q).trans dv)
        have eq : (Q.erase q).filter (·∣b)=(Q.filter (·∣b)).erase q := by
          ext p
          simp only [mem_filter,mem_erase]
          tauto
        rw [eq,card_erase_of_mem (mem_filter.mpr ⟨hq,qb⟩)]
        omega
      have b := ih (d*q) (Q.erase q) (Nat.mul_pos dp (qp q hq).1.pos)
        (fun p hp=>qp p (sub hp)) cop rm
      have m : reciprocalMass (Q.erase q)≤reciprocalMass Q := by
        exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)
      exact b.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (masspos _) m k) kn) (by positivity))
    rw [anchor_sifted_moment_step E Q d k cd]
    refine (sum_le_sum step).trans_eq ?_
    change (∑ q∈Q,K*(reciprocalMass Q)^k/((d*q:ℕ):ℝ))=
      K*(reciprocalMass Q)^(k+1)/(d:ℝ)
    calc
      _ = ∑ q∈Q,(K*(reciprocalMass Q)^k/(d:ℝ))*(1/(q:ℝ)) := by
        apply sum_congr rfl
        intro q _
        rw [Nat.cast_mul]
        ring
      _ = _ := by rw [← mul_sum,← reciprocalMass,pow_succ]; ring

/-- Finite conditional tail (5) on the exact small-prime quotient.
The extra residual prime guarantees sufficient room for the short sieve
at every terminal ordered tuple; no independence of divisibility is used. -/
theorem anchor_conditional_sifted_tail :
    ∃ C : ℝ, 0<C ∧ ∀ (H U k : ℕ) (Q : Finset ℕ),
      2≤U → (∀ q∈Q,q.Prime ∧ U<q) →
      let E := (siftRows (window 0 H) (primesTo U)).filter
        (fun b=>k+1≤(Q.filter (·∣b)).card)
      (E.card:ℝ)≤C*(H:ℝ)*(∏ p∈primesTo U,(1-1/(p:ℝ)))*
        (reciprocalMass Q)^k/(k.factorial:ℝ) := by
  refine ⟨anchorShortConstant,anchor_short_constant_pos,?_⟩
  intro H U k Q hu qp E
  have es : E⊆siftRows (window 0 H) (primesTo U) := filter_subset _ _
  have room (b : ℕ) (hb : b∈E) : k+1≤(Q.filter (·∣b)).card := (mem_filter.mp hb).2
  have bd := anchor_sifted_moment_bound H U 1 k E Q hu one_pos es qp
    (fun q _=>Nat.coprime_one_left q) (fun b hb _=>room b hb)
  have rank (n j : ℕ) :
      0≤falling j (n:ℝ) ∧ (j≤n → (j.factorial:ℝ)≤falling j (n:ℝ)) := by
    induction j generalizing n with
    | zero => simp [falling]
    | succ j ih =>
      cases n with
      | zero => simp [falling]
      | succ n =>
        rw [falling,Nat.cast_succ,add_sub_cancel_right,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
        exact ⟨mul_nonneg (by positivity) (ih n).1,fun h=>
          mul_le_mul (by exact_mod_cast h) ((ih n).2 (Nat.le_of_succ_le_succ h))
            (Nat.cast_nonneg _) (by positivity)⟩
  have each (b : ℕ) (hb : b∈E) : (k.factorial:ℝ)≤falling k (saturationLoad Q b) := by
    rw [show saturationLoad Q b=((Q.filter (·∣b)).card:ℝ) by simp [saturationLoad,sum_boole]]
    exact (rank _ k).2 (by have h:=room b hb; omega)
  have e := sum_le_sum each
  simp only [sum_const,nsmul_eq_mul] at e
  have hp : (0:ℝ)<k.factorial := by exact_mod_cast Nat.factorial_pos k
  simp only [anchorSiftedMoment,one_dvd,if_true,Nat.cast_one,div_one] at bd
  exact (le_div_iff₀ hp).mpr (e.trans bd)

private theorem anchor_lcm_products (A E : Finset ℕ) (primes : ∀ p∈A∪E,p.Prime) :
    (A.prod id).lcm (E.prod id)=(A∪E).prod id := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (prod_dvd_prod_of_subset A (A∪E) id subset_union_left)
      (prod_dvd_prod_of_subset E (A∪E) id subset_union_right)
  · apply prod_primes_dvd _ (fun p hp=>(primes p hp).prime)
    intro p hp
    rcases mem_union.mp hp with ha|he
    · exact (dvd_prod_of_mem id ha).trans (Nat.dvd_lcm_left _ _)
    · exact (dvd_prod_of_mem id he).trans (Nat.dvd_lcm_right _ _)


/-- Exact finite bank assembly for the original family-transfer theorem.
The residual witnesses are the source rows of Lemma 2 after division by
hqd. The target bank is the actual exact-profile divisibility filter,
not an abstract family supplied with assumed bank estimates. The short
error is the actual intersection sum, explicitly allowed in (8). -/
theorem anchor_exact_family_transfer (ε δ : ℝ) (ep : 0<ε) (dp : 0<δ) (du : δ<1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ D : ℝ in Filter.atTop,
      let B := Real.exp D/(D^2*Real.log D)
      let U := Real.exp B
      ∀ (s M h q R : ℕ) (P Q₀ Q₁ : Finset ℕ) (F : Finset (Finset ℕ))
        (T : Finset ℕ → Finset ℕ) (b : Finset ℕ → ℕ) (t : ℕ → ℝ),
        0<h → 0<q → 2≤U →
        Q₀∪Q₁=primesTo ⌊U⌋₊ →
        (∀ p∈Q₀, p.Prime ∧ Real.log p≤B/D^2) →
        (∀ p∈Q₁, p.Prime ∧ B/D^2<Real.log p ∧ Real.log p≤B) →
        (∀ p∈primesTo ⌊U⌋₊, ¬p∣q) →
        (∀ p∈P,p.Prime ∧ U<(p:ℝ)) →
        (∀ A∈F,A⊆P ∧ A.card≤R) →
        (∀ A∈F, 0<b A ∧ (b A:ℝ)≤(M:ℝ)/(h*q*(A.prod id):ℕ) ∧
          (∀ p∈T A,p.Prime ∧ B<Real.log p ∧ (p≠q → p∣b A)) ∧
          ε≤∑ p∈T A,t p ∧ (∀ p∈T A,t p≤2*Real.log D/D)) →
        let V := ∏ p∈primesTo ⌊U⌋₊,(1-1/(p:ℝ))
        let H := (M:ℝ)/(h*q:ℕ)
        let banks := fun A : Finset ℕ => (window s M).filter
          (fun z => h*q*(A.prod id)∣z ∧ ∀ p∈primesTo ⌊U⌋₊,¬p∣z/h)
        let long := fun A E : Finset ℕ => U*((A.prod id).lcm (E.prod id):ℕ)≤H
        let S := H*V*∑ A∈F,1/((A.prod id:ℕ):ℝ)
        let err := ∑ A∈F,∑ E∈F.filter (fun E=>¬long A E),((banks A∩banks E).card:ℝ)
        ((1-δ)*S)^2≤((F.biUnion banks).card:ℝ)*
          (C*(2:ℝ)^R*Real.exp (∑ p∈P,1/(p:ℝ))*S+err) := by
  classical
  obtain ⟨C,cp,short⟩ := selberg_short_window_mertens
  refine ⟨C,cp,?_⟩
  filter_upwards [anchor_single_bank ε δ ep dp] with D one
  intro B U s M h q R P Q₀ Q₁ F T b t hp qp u2 partition small band qfree outer fam witness V H banks long S err
  let Q := primesTo ⌊U⌋₊
  have prime (p : ℕ) (hp : p∈Q) : p.Prime := (mem_filter.mp hp).2
  have ple (p : ℕ) (hp : p∈Q) : (p:ℝ)≤U :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1))).trans
      (Nat.floor_le (by linarith))
  have vn : 0≤V := by
    change 0≤∏ p∈Q,(1-1/(p:ℝ))
    apply prod_nonneg
    intro p hp
    have pp : (2:ℝ)≤p := by exact_mod_cast (prime p hp).two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  have pos (A : Finset ℕ) (ha : A⊆P) : 0<A.prod id :=
    prod_pos (fun p hp=> (outer p (ha hp)).1.pos)
  have free (A : Finset ℕ) (ha : A⊆P) (p : ℕ) (hp : p∈Q) :
      ¬p∣q*A.prod id := by
    intro d
    rcases (prime p hp).dvd_mul.mp d with l|r
    · exact qfree p hp l
    · have no (j : ℕ) (hj : j∈A) : ¬p∣j := by
        intro dv
        have eq : p=j := (Nat.prime_dvd_prime_iff_eq (prime p hp) (outer j (ha hj)).1).mp dv
        have bad := (outer j (ha hj)).2
        rw [← eq] at bad
        exact (not_lt_of_ge (ple p hp)) bad
      have notprod (S : Finset ℕ) (ss : S⊆A) : ¬p∣S.prod id := by
        induction S using Finset.induction_on with
        | empty => simpa using (prime p hp).not_dvd_one
        | @insert j S hj ih =>
          rw [prod_insert hj]
          intro dv
          rcases (prime p hp).dvd_mul.mp dv with d|d
          · exact no j (ss (mem_insert_self _ _)) d
          · exact ih (fun x hx=>ss (mem_insert_of_mem hx)) d
      exact notprod A (fun _ h=>h) r
  have split : Disjoint Q₀ Q₁ :=
    disjoint_left.mpr fun p hp hq=> (not_lt_of_ge (small p hp).2) (band p hq).2.1
  have ve : sieveProd Q₀ (-1)*sieveProd Q₁ (-1)=V := by
    unfold sieveProd
    rw [← prod_union split,partition]
    change (∏ p ∈ Q, (1+(-1:ℝ)/p)) = (∏ p ∈ Q, (1-1/(p:ℝ)))
    apply prod_congr rfl
    intro p _
    rw [neg_div,sub_eq_add_neg]
  have sie (I : Finset ℕ) : siftRows (siftRows I Q₀) Q₁=siftRows I Q := by
    ext x
    simp only [siftRows,mem_filter]
    have eqQ : Q₀ ∪ Q₁ = Q := partition
    rw [← eqQ]
    simp only [mem_union]
    constructor
    · rintro ⟨⟨hx,hs⟩,ht⟩
      exact ⟨hx,fun p h=>h.elim (hs p) (ht p)⟩
    · rintro ⟨hx,hs⟩
      exact ⟨⟨hx,fun p h=>hs p (Or.inl h)⟩,fun p h=>hs p (Or.inr h)⟩
  have quotient (A : Finset ℕ) (ha : A⊆P) :
      (banks A).card =
        (siftRows (Ioc ⌊(s:ℝ)/(h*q*(A.prod id):ℕ)⌋₊
          ⌊(s:ℝ)/(h*q*(A.prod id):ℕ)+(M:ℝ)/(h*q*(A.prod id):ℕ)⌋₊) Q).card := by
    have dd := Nat.mul_pos qp (pos A ha)
    have k := anchor_exact_profile_quotient s M h (q*A.prod id) Q hp dd prime (free A ha)
    rw [← Nat.mul_assoc] at k
    have z₁ : ⌊(s:ℝ)/(h*q*(A.prod id):ℕ)⌋₊=s/(h*q*A.prod id) :=
      Nat.floor_div_eq_div s _
    have z₂ : ⌊(s:ℝ)/(h*q*(A.prod id):ℕ)+(M:ℝ)/(h*q*(A.prod id):ℕ)⌋₊=
        (s+M)/(h*q*A.prod id) := by
      rw [← add_div,← Nat.cast_add]
      exact Nat.floor_div_eq_div (s+M) _
    rw [z₁,z₂]
    exact k
  have Hn : 0≤H := by dsimp [H]; positivity
  have oneBank (A : Finset ℕ) (ha : A∈F) :
      (1-δ)*(H*V/(A.prod id:ℕ))≤(banks A).card := by
    have aw := witness A ha
    have e := one ((s:ℝ)/(h*q*(A.prod id):ℕ)) ((M:ℝ)/(h*q*(A.prod id):ℕ))
      Q₀ Q₁ (T A) q (b A) t (by positivity) aw.1 aw.2.1 aw.2.2.1
      aw.2.2.2.1 aw.2.2.2.2 small band
    dsimp only at e
    rw [ve,sie,← quotient A (fam A ha).1] at e
    convert e using 1
    dsimp [H]
    push_cast
    ring
  have inter (A E : Finset ℕ) (ha : A∈F) (he : E∈F) :
      banks A∩banks E=banks (A∪E) := by
    have x := anchor_lcm_products A E (fun p hp=> (outer p
      ((union_subset (fam A ha).1 (fam E he).1) hp)).1)
    ext z
    simp only [banks,mem_inter,mem_filter]
    rw [← x,← Nat.lcm_mul_left,Nat.lcm_dvd_iff]
    tauto
  have longPair (A : Finset ℕ) (ha : A∈F) (E : Finset ℕ) (he : E∈F) (le : long A E) :
      ((banks A∩banks E).card:ℝ)≤C*(H*V)/((A.prod id).lcm (E.prod id):ℕ) := by
    let J := A∪E
    have js : J⊆P := union_subset (fam A ha).1 (fam E he).1
    have e := anchor_lcm_products A E (fun p hp=> (outer p (js hp)).1)
    have jp := pos J js
    have room : U≤(M:ℝ)/(h*q*(J.prod id):ℕ) := by
      have ll : U*((J.prod id:ℕ):ℝ)≤H := by simpa only [long,e,J] using le
      have l := (le_div_iff₀ (show 0<((J.prod id:ℕ):ℝ) by exact_mod_cast jp)).mpr ll
      convert l using 1
      dsimp [H]
      push_cast
      ring
    have bd := short ((s:ℝ)/(h*q*(J.prod id):ℕ)) ((M:ℝ)/(h*q*(J.prod id):ℕ))
      U (by positivity) u2 room
    rw [inter A E ha he,quotient J js]
    refine bd.trans_eq ?_
    dsimp [H,V,Q]
    rw [e]
    push_cast
    ring
  have bd := anchor_family_transfer_of_bank_bounds P F banks long
    (fun p hp=>(outer p hp).1) (fun A ha=>(fam A ha).1) R (fun A ha=>(fam A ha).2)
    (H*V) C (1-δ) (mul_nonneg Hn vn) cp.le (by linarith) oneBank longPair
  exact bd

/-- Theorem 4 (8), using the universal shifted count for every short pair. -/
theorem anchor_family_floor_transfer (ε δ : ℝ) (ep : 0<ε) (dp : 0<δ) (du : δ<1) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ D : ℝ in Filter.atTop,
      let B := Real.exp D/(D^2*Real.log D)
      let U := Real.exp B
      ∀ (s M h q R : ℕ) (P Q₀ Q₁ : Finset ℕ) (F : Finset (Finset ℕ))
        (T : Finset ℕ → Finset ℕ) (b : Finset ℕ → ℕ) (t : ℕ → ℝ),
        0<h → 0<q → 2≤U →
        Q₀∪Q₁=primesTo ⌊U⌋₊ →
        (∀ p∈Q₀, p.Prime ∧ Real.log p≤B/D^2) →
        (∀ p∈Q₁, p.Prime ∧ B/D^2<Real.log p ∧ Real.log p≤B) →
        (∀ p∈primesTo ⌊U⌋₊, ¬p∣q) →
        (∀ p∈P,p.Prime ∧ U<(p:ℝ)) →
        (∀ A∈F,A⊆P ∧ A.card≤R) →
        (∀ A∈F, 0<b A ∧ (b A:ℝ)≤(M:ℝ)/(h*q*(A.prod id):ℕ) ∧
          (∀ p∈T A,p.Prime ∧ B<Real.log p ∧ (p≠q → p∣b A)) ∧
          ε≤∑ p∈T A,t p ∧ (∀ p∈T A,t p≤2*Real.log D/D)) →
        let V := ∏ p∈primesTo ⌊U⌋₊,(1-1/(p:ℝ))
        let H := (M:ℝ)/(h*q:ℕ)
        let banks := fun A : Finset ℕ => (window s M).filter
          (fun z => h*q*(A.prod id)∣z ∧ ∀ p∈primesTo ⌊U⌋₊,¬p∣z/h)
        let long := fun A E : Finset ℕ => U*((A.prod id).lcm (E.prod id):ℕ)≤H
        let S := H*V*∑ A∈F,1/((A.prod id:ℕ):ℝ)
        let err := ∑ A∈F,∑ E∈F.filter (fun E=>¬long A E),
          ((M / (h*q*((A.prod id).lcm (E.prod id))) + 1 : ℕ) : ℝ)
        ((1-δ)*S)^2≤((F.biUnion banks).card:ℝ)*
          (C*(2:ℝ)^R*Real.exp (∑ p∈P,1/(p:ℝ))*S+err) := by
  classical
  obtain ⟨C,cp,transfer⟩ := anchor_exact_family_transfer ε δ ep dp du
  refine ⟨C,cp,?_⟩
  filter_upwards [transfer] with D actual
  intro B U s M h q R P Q₀ Q₁ F T b t hp qp u2 partition small band qfree outer fam witness V H banks long S err
  have bound := actual s M h q R P Q₀ Q₁ F T b t hp qp u2 partition small band qfree outer fam witness
  refine le_trans bound (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (Nat.cast_nonneg _))
  apply sum_le_sum
  intro A ha
  apply sum_le_sum
  intro E he
  have ef := (mem_filter.mp he).1
  let m := h*q*((A.prod id).lcm (E.prod id))
  have pos (J : Finset ℕ) (hj : J∈F) : 0<J.prod id :=
    prod_pos (fun p hh => (outer p ((fam J hj).1 hh)).1.pos)
  have mp : 0<m := Nat.mul_pos (Nat.mul_pos hp qp) (Nat.lcm_pos (pos A ha) (pos E ef))
  have sub : banks A ∩ banks E ⊆ (window s M).filter (m ∣ ·) := by
    intro z hz
    obtain ⟨az,ez⟩ := mem_inter.mp hz
    obtain ⟨win,da,_⟩ := mem_filter.mp az
    refine mem_filter.mpr ⟨win,?_⟩
    dsimp only [m]
    rw [← Nat.lcm_mul_left,Nat.lcm_dvd_iff]
    exact ⟨da,(mem_filter.mp ez).2.1⟩
  exact Nat.cast_le.mpr ((card_le_card sub).trans (countLevel_window_error s M m mp).2)

end
end Erdos708
