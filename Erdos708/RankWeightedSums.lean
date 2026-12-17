import Mathlib.Data.Complex.ExponentialBounds
import Erdos708.FewFactorsDensity
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.NumberTheory.VonMangoldt

namespace Erdos708
open Finset Real
open scoped ArithmeticFunction
noncomputable section

def rankWeight (z : ℝ) (n : ℕ) : ℝ :=
  if n=0 then 0 else z^n.primeFactorsList.length

theorem rank_weight_mul (z : ℝ) (m n : ℕ) :
    rankWeight z (m*n)=rankWeight z m*rankWeight z n := by
  by_cases hm : m=0
  · simp [rankWeight,hm]
  by_cases hn : n=0
  · simp [rankWeight,hn]
  have e := (Nat.perm_primeFactorsList_mul hm hn).length_eq
  simp only [List.length_append] at e
  simp [rankWeight,hm,hn,mul_ne_zero hm hn,e,pow_add]

private def rankFn (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨rankWeight z,by simp [rankWeight]⟩

private def rankHarmonicFn (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n=>rankWeight z n/(n:ℝ),by simp⟩

private theorem rankFn_mult (z : ℝ) : (rankFn z).IsMultiplicative := by
  refine ⟨by simp [rankFn,rankWeight],?_⟩
  intro m n _
  exact rank_weight_mul z m n

private theorem rankHarmonic_mult (z : ℝ) : (rankHarmonicFn z).IsMultiplicative := by
  refine ⟨by simp [rankHarmonicFn,rankWeight],?_⟩
  intro m n _
  change rankWeight z (m*n)/((m*n:ℕ):ℝ)=_
  rw [rank_weight_mul,Nat.cast_mul]
  exact (div_mul_div_comm _ _ _ _).symm

private theorem rankWeight_prime_pow (z : ℝ) (p j : ℕ) (pp : p.Prime) :
    rankWeight z (p^j)=z^j := by
  simp [rankWeight,pp.ne_zero,pp.primeFactorsList_pow]

private theorem geometric_bound (x : ℝ) (xp : 0≤x) (xl : x<1) (n : ℕ) :
    (∑ j∈range n,x^j)≤(1-x)⁻¹ := by
  have identity (n : ℕ) : (∑ j∈range n,x^j)*(1-x)=1-x^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,ih,pow_succ]
      ring
  rw [← one_div]
  apply (le_div_iff₀ (sub_pos.mpr xl)).mpr
  rw [identity]
  exact sub_le_self _ (pow_nonneg xp _)

/-- The weighted divisor sum retains the rank subtraction in the
growing-rank conflict estimate, including repeated prime factors. -/
theorem rank_weighted_divisor_bound (z : ℝ) (zp : 0≤z) (n : ℕ) (np : 0<n) :
    (∑ d∈n.divisors,rankWeight z d)≤(1+z)^n.primeFactorsList.length := by
  let F := rankFn z * (ζ : ArithmeticFunction ℝ)
  have mult : F.IsMultiplicative := (rankFn_mult z).mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have e := mult.multiplicative_factorization F np.ne'
  change F n=∏ p∈n.primeFactors,F (p^n.factorization p) at e
  have val (m : ℕ) : F m=∑ d∈m.divisors,rankWeight z d :=
    ArithmeticFunction.coe_mul_zeta_apply
  simp_rw [val] at e
  rw [e,← prime_rank_sum,← prod_pow_eq_pow_sum]
  apply prod_le_prod
  · intro p hp
    exact sum_nonneg fun d _=>by unfold rankWeight; split <;> positivity
  · intro p hp
    rw [Nat.sum_divisors_prime_pow (Nat.prime_of_mem_primeFactors hp)]
    simp_rw [rankWeight_prime_pow z p _ (Nat.prime_of_mem_primeFactors hp)]
    let k := n.factorization p
    change (∑ j∈range (k+1),z^j)≤(1+z)^k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ]
      have h := pow_le_pow_left₀ zp (show z≤1+z by linarith) k
      have h' := mul_le_mul_of_nonneg_right h zp
      rw [pow_succ,pow_succ]
      nlinarith only [ih,h']

/-- Finite Euler product for the weighted harmonic sum in §3 of
growing-prime-factors. The product of p^M is used only as a finite
divisor bank, not as a bound on the integers being counted. -/
theorem rank_weighted_harmonic_euler (z : ℝ) (zp : 0<z) (zl : z<1) (M : ℕ) :
    (∑ n∈window 0 M,rankWeight z n/(n:ℝ))≤
      ∏ p∈primesTo M,(1-z/(p:ℝ))⁻¹ := by
  classical
  let P := primesTo M
  let L := ∏ p∈P,p^M
  let F := rankHarmonicFn z * (ζ : ArithmeticFunction ℝ)
  have pp (p : ℕ) (hp : p∈P) : p.Prime := (mem_filter.mp hp).2
  have lp : 0<L := prod_pos fun p hp=>pow_pos (pp p hp).pos _
  have sub : window 0 M⊆L.divisors := by
    intro n hn
    have bd : 0<n ∧ n≤M := by simpa [window] using hn
    have sup : n.primeFactors⊆P := by
      intro p hp
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd bd.1 dv).trans bd.2)),pr⟩
    have d : n∣L := by
      rw [← Nat.factorization_prod_pow_eq_self bd.1.ne']
      apply dvd_trans (prod_dvd_prod_of_subset n.primeFactors P (fun p=>p^n.factorization p) sup)
      exact prod_dvd_prod_of_dvd _ _ (fun p hp=>pow_dvd_pow _ ((Nat.factorization_lt p bd.1.ne').le.trans bd.2))
    exact Nat.mem_divisors.mpr ⟨d,lp.ne'⟩
  have mult : F.IsMultiplicative := (rankHarmonic_mult z).mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have pair : (↑P : Set ℕ).Pairwise (fun p q=>Nat.Coprime (p^M) (q^M)) := by
    intro p hp q hq ne
    exact ((Nat.coprime_primes (pp p hp) (pp q hq)).mpr ne).pow _ _
  have e := mult.map_prod (fun p=>p^M) P pair
  have val (m : ℕ) : F m=∑ d∈m.divisors,rankWeight z d/(d:ℝ) :=
    ArithmeticFunction.coe_mul_zeta_apply
  change F L=∏ p∈P,F (p^M) at e
  simp_rw [val] at e
  calc
    _ ≤ ∑ n∈L.divisors,rankWeight z n/(n:ℝ) := sum_le_sum_of_subset_of_nonneg sub
      (fun n _ _=>div_nonneg (by unfold rankWeight; split <;> positivity) (Nat.cast_nonneg _))
    _ = _ := e
    _ ≤ _ := by
      apply prod_le_prod
      · intro p hp
        exact sum_nonneg fun n _=>div_nonneg (by unfold rankWeight; split <;> positivity) (Nat.cast_nonneg _)
      · intro p hp
        rw [Nat.sum_divisors_prime_pow (pp p hp)]
        simp_rw [rankWeight_prime_pow z p _ (pp p hp),Nat.cast_pow,← div_pow]
        exact geometric_bound _ (by positivity)
          ((div_lt_one (by exact_mod_cast (pp p hp).pos)).mpr
            (zl.trans_le (by exact_mod_cast (pp p hp).one_le))) _

/-- The rank-weighted Euler product has the sharp logarithmic exponent z.
The absolute remainder is bounded by the checked prime-log tail. -/
theorem rank_weighted_euler_log_bound (z : ℝ) (zp : 0<z) (zl : z<1)
    (M : ℕ) (hm : 2≤M) :
    (∏ p∈primesTo M,(1-z/(p:ℝ))⁻¹)≤
      exp (z*(1+log 4/log 2-log (log 2))+2/log 2) * (log (M:ℝ))^z := by
  let P := primesTo M
  let C := 1+log 4/log 2-log (log 2)
  have l2 : 0<log (2:ℝ) := log_pos (by norm_num)
  have ln : 0<log (M:ℝ) := log_pos (by exact_mod_cast (show 1<M by omega))
  have pt (p : ℕ) (hp : p∈P) : (2:ℝ)≤p :=
    by exact_mod_cast (mem_filter.mp hp).2.two_le
  have fp (p : ℕ) (hp : p∈P) : 0<1-z/(p:ℝ) := by
    have pr := pt p hp
    have d : z/(p:ℝ)<1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have point (p : ℕ) (hp : p∈P) :
      log ((1-z/(p:ℝ))⁻¹)≤z*(1/(p:ℝ))+log p/((p:ℝ)*(p-1))/log 2 := by
    have pr := pt p hp
    have pp : 0<(p:ℝ) := by linarith
    have pm : 0<(p:ℝ)-1 := by linarith
    let w := z/(p:ℝ)
    let v := 1/(p:ℝ)
    have wp : 0≤w := by dsimp [w]; positivity
    have wv : w≤v := div_le_div_of_nonneg_right zl.le pp.le
    have vl : v<1 := (div_lt_one pp).mpr (by linarith)
    have vp : 0≤v := by dsimp [v]; positivity
    have wl : w<1 := wv.trans_lt vl
    have hs : w^2≤v^2 := pow_le_pow_left₀ wp wv 2
    have ratio : w^2/(1-w)≤v^2/(1-v) := by
      apply (div_le_div_iff₀ (sub_pos.mpr wl) (sub_pos.mpr vl)).mpr
      exact mul_le_mul hs (by linarith) (by linarith) (sq_nonneg _)
    have eq : (1-w)⁻¹-1=w+w^2/(1-w) := by
      field_simp [(sub_pos.mpr wl).ne'] <;> ring
    have veq : v^2/(1-v)=1/((p:ℝ)*(p-1)) := by
      dsimp [v]
      have vn : (1-1/(p:ℝ))≠0 := (sub_pos.mpr vl).ne'
      field_simp [pp.ne',pm.ne',vn] <;> ring
    have e := log_le_sub_one_of_pos (inv_pos.mpr (sub_pos.mpr wl))
    rw [eq] at e
    rw [veq] at ratio
    have l := log_le_log (by norm_num : (0:ℝ)<2) pr
    have rem : 1/((p:ℝ)*(p-1))≤log p/((p:ℝ)*(p-1))/log 2 := by
      apply (le_div_iff₀ l2).mpr
      rw [div_mul_eq_mul_div,one_mul]
      exact div_le_div_of_nonneg_right l (mul_pos pp pm).le
    change log ((1-w)⁻¹)≤z*(1/(p:ℝ))+_
    have weq : w=z*(1/(p:ℝ)) := by dsimp [w]; ring
    linarith only [e,ratio,rem,weq]
  have sum := sum_le_sum point
  rw [sum_add_distrib,← mul_sum] at sum
  simp only [div_eq_mul_inv,← sum_mul] at sum
  have tail := div_le_div_of_nonneg_right (prime_log_tail M) l2.le
  have recip := mul_le_mul_of_nonneg_left (prime_reciprocal_loglog_upper M hm) zp.le
  have logs := log_prod P (fun p=> (1-z/(p:ℝ))⁻¹)
    (fun p hp=>(inv_pos.mpr (fp p hp)).ne')
  have prodp := prod_pos (fun p hp=>inv_pos.mpr (fp p hp))
  have bd : log (∏ p∈P,(1-z/(p:ℝ))⁻¹)≤z*C+2/log 2+z*log (log M) := by
    dsimp [C]
    simp only [div_eq_mul_inv,← sum_mul] at tail recip logs ⊢
    linarith only [sum,tail,recip,logs]
  have ex := exp_le_exp.mpr bd
  rw [exp_log prodp,exp_add,mul_comm z (log (log M)),← rpow_def_of_pos ln] at ex
  exact ex

theorem rank_weighted_harmonic_bound (z : ℝ) (zp : 0<z) (zl : z<1)
    (M : ℕ) (hm : 2≤M) :
    (∑ n∈window 0 M,rankWeight z n/(n:ℝ))≤
      exp (z*(1+log 4/log 2-log (log 2))+2/log 2) * (log (M:ℝ))^z := by
  exact (rank_weighted_harmonic_euler z zp zl M).trans
    (rank_weighted_euler_log_bound z zp zl M hm)

/-- The weighted von Mangoldt sum is linear, with no restriction on the
rank or on the lengths of prime power layers. -/
theorem rank_weighted_mangoldt_bound (z : ℝ) (zp : 0<z) (zl : z<1) (M : ℕ) :
    (∑ n∈window 0 M,rankWeight z n*Λ n)≤(M:ℝ)*log 4/(1-z) := by
  classical
  let P := primesTo M
  let V := window 0 M
  let Q := P ×ˢ Icc 1 M
  let g := fun x : ℕ×ℕ=>x.1^x.2
  let F := fun n : ℕ=>rankWeight z n*Λ n
  have fpos (n : ℕ) : 0≤F n := by
    apply mul_nonneg _ ArithmeticFunction.vonMangoldt_nonneg
    unfold rankWeight
    split <;> positivity
  have sub : V.filter IsPrimePow⊆Q.image g := by
    intro n hn
    obtain ⟨nv,h⟩ := mem_filter.mp hn
    have bd : 0<n ∧ n≤M := by simpa [V,window] using nv
    obtain ⟨p,k,pp,kp,rfl⟩ := (isPrimePow_nat_iff _).mp h
    have p_le : p≤p^k := Nat.le_of_dvd (pow_pos pp.pos _) (dvd_pow_self _ kp.ne')
    have k_le : k≤p^k := by
      exact (Nat.lt_two_pow_self : k<2^k).le.trans (Nat.pow_le_pow_left pp.two_le k)
    refine mem_image.mpr ⟨(p,k),mem_product.mpr ⟨?_,mem_Icc.mpr ⟨kp,k_le.trans bd.2⟩⟩,rfl⟩
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (p_le.trans bd.2)),pp⟩
  have eq : (∑ n∈V,F n)=∑ n∈V.filter IsPrimePow,F n := by
    symm
    apply sum_subset (filter_subset _ _)
    intro n hn h
    have nz : ¬IsPrimePow n := fun p=>h (mem_filter.mpr ⟨hn,p⟩)
    simp [F,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr nz]
  have theta : (∑ p∈P,log (p:ℝ))≤(M:ℝ)*log 4 := by
    have upper : (∏ p∈P,(p:ℝ))≤(4:ℝ)^M := by
      rw [← Nat.cast_prod]
      exact_mod_cast primorial_le_4_pow M
    have pos (p : ℕ) (hp : p∈P) : (0:ℝ)<p := by
      exact_mod_cast (mem_filter.mp hp).2.pos
    have h := log_le_log (prod_pos pos) upper
    rwa [Real.log_prod _ _ (fun p hp=>(pos p hp).ne'),Real.log_pow] at h
  have layer : (∑ j∈Icc 1 M,z^j)≤(1-z)⁻¹ := by
    apply le_trans _ (geometric_bound z zp.le zl (M+1))
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _=>pow_nonneg zp.le _)
    intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hj).2)
  calc
    _ = ∑ n∈V.filter IsPrimePow,F n := eq
    _ ≤ ∑ n∈Q.image g,F n := sum_le_sum_of_subset_of_nonneg sub (fun n _ _=>fpos n)
    _ ≤ ∑ x∈Q,F (g x) := sum_image_le_of_nonneg (fun n _=>fpos n)
    _ = ∑ p∈P,∑ j∈Icc 1 M,z^j*log (p:ℝ) := by
      rw [sum_product]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro j hj
      have pp := (mem_filter.mp hp).2
      have jp : j≠0 := by have := (mem_Icc.mp hj).1; omega
      change rankWeight z (p^j)*Λ (p^j)=_
      rw [rankWeight_prime_pow z p j pp,ArithmeticFunction.vonMangoldt_apply_pow jp,
        ArithmeticFunction.vonMangoldt_apply_prime pp]
    _ = (∑ p∈P,log (p:ℝ))*(∑ j∈Icc 1 M,z^j) := by
      rw [sum_mul]
      apply sum_congr rfl
      intro p hp
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      ring
    _ ≤ ((M:ℝ)*log 4)*(1-z)⁻¹ :=
      mul_le_mul theta layer (sum_nonneg (fun j _=>pow_nonneg zp.le _))
        (by positivity)
    _ = _ := by ring


/-- The weighted logarithmic sum, after reindexing n=m*d. -/
theorem rank_weighted_log_sum (z : ℝ) (zp : 0<z) (zl : z<1) (M : ℕ) :
    (∑ n∈window 0 M,rankWeight z n*log (n:ℝ))≤
      (log 4/(1-z))*(M:ℝ)*(∑ n∈window 0 M,rankWeight z n/(n:ℝ)) := by
  classical
  let V := window 0 M
  let f := rankWeight z
  let S := V.sigma (fun n=>n.divisors)
  let T := V.sigma (fun m=>window 0 (M/m))
  have fpos (n : ℕ) : 0≤f n := by
    dsimp [f,rankWeight]
    split <;> positivity
  have reindex :
      (∑ n∈V,∑ d∈n.divisors,f (n/d)*(f d*Λ d)) =
        ∑ m∈V,∑ d∈window 0 (M/m),f m*(f d*Λ d) := by
    rw [Finset.sum_sigma' V (fun n => n.divisors) (fun n d => f (n/d)*(f d*Λ d)),
      Finset.sum_sigma' V (fun m => window 0 (M/m)) (fun m d => f m*(f d*Λ d))]
    apply sum_bij' (fun (x : Sigma (fun _ : ℕ=>ℕ)) _=>⟨x.1/x.2,x.2⟩)
      (fun (x : Sigma (fun _ : ℕ=>ℕ)) _=>⟨x.1*x.2,x.2⟩)
    · intro x hx
      obtain ⟨nv,dv⟩ := mem_sigma.mp hx
      have nbd : 0<x.1 ∧ x.1≤M := by simpa [V,window] using nv
      have d := (Nat.mem_divisors.mp dv).1
      have dp : 0<x.2 := Nat.pos_of_dvd_of_pos d nbd.1
      have qp : 0<x.1/x.2 := Nat.div_pos (Nat.le_of_dvd nbd.1 d) dp
      have qbd : x.1/x.2≤M := (Nat.div_le_self _ _).trans nbd.2
      apply mem_sigma.mpr
      refine ⟨by simpa [V,window] using And.intro qp qbd,?_⟩
      have db : x.2≤M/(x.1/x.2) := by
        apply (Nat.le_div_iff_mul_le qp).mpr
        rw [mul_comm,Nat.div_mul_cancel d]
        exact nbd.2
      simpa [window] using And.intro dp db
    · intro x hx
      obtain ⟨mv,dv⟩ := mem_sigma.mp hx
      have mbd : 0<x.1 ∧ x.1≤M := by simpa [V,window] using mv
      have dbd : 0<x.2 ∧ x.2≤M/x.1 := by simpa [window] using dv
      have bd : x.1*x.2≤M := by
        rw [mul_comm]
        exact (Nat.le_div_iff_mul_le mbd.1).mp dbd.2
      have pos := mul_pos mbd.1 dbd.1
      exact mem_sigma.mpr ⟨by simpa [V,window] using And.intro pos bd,
        Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,pos.ne'⟩⟩
    · intro x hx
      obtain ⟨_,dv⟩ := mem_sigma.mp hx
      have eq := Nat.div_mul_cancel (Nat.mem_divisors.mp dv).1
      cases x
      simp_all
    · intro x hx
      obtain ⟨_,dv⟩ := mem_sigma.mp hx
      have dp : 0<x.2 := by have h := mem_Ioc.mp dv; omega
      have eq : x.1*x.2/x.2=x.1 := Nat.mul_div_cancel _ dp
      cases x
      simp_all
    · intro x hx
      rfl
  have inner (n : ℕ) (hn : n∈V) :
      f n*log (n:ℝ)=∑ d∈n.divisors,f (n/d)*(f d*Λ d) := by
    rw [← ArithmeticFunction.vonMangoldt_sum,mul_sum]
    apply sum_congr rfl
    intro d hd
    have eq : n/d*d=n := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
    have ff := rank_weight_mul z (n/d) d
    rw [eq] at ff
    change f n=f (n/d)*f d at ff
    rw [ff,mul_assoc]
  calc
    _ = ∑ n∈V,∑ d∈n.divisors,f (n/d)*(f d*Λ d) := sum_congr rfl inner
    _ = _ := reindex
    _ ≤ ∑ m∈V,f m*((M:ℝ)/(m:ℝ)*log 4/(1-z)) := by
      apply sum_le_sum
      intro m hm
      rw [← mul_sum]
      have h := rank_weighted_mangoldt_bound z zp zl (M/m)
      have mp : 0<m := (mem_Ioc.mp hm).1
      have b : ((M/m:ℕ):ℝ)≤(M:ℝ)/(m:ℝ) := by
        apply (le_div_iff₀ (by exact_mod_cast mp)).mpr
        exact_mod_cast Nat.div_mul_le_self M m
      exact mul_le_mul_of_nonneg_left (h.trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b (log_nonneg (by norm_num))) (sub_pos.mpr zl).le))
        (fpos m)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro m hm
      dsimp [f]
      ring


/-- Uniform weighted lower-tail estimate. The constant is independent of k. -/
theorem rank_few_factors_log_bound (z : ℝ) (zp : 0<z) (zl : z<1)
    (k M : ℕ) (hm : 2≤M) (hl : 1≤log (M:ℝ)) :
    (fewFactors k M:ℝ)*z^k*log (M:ℝ)≤
      (2+2*(log 4/(1-z))*exp (z*(1+log 4/log 2-log (log 2))+2/log 2)) *
        (M:ℝ)*(log (M:ℝ))^z := by
  classical
  let V := window 0 M
  let F := (Icc 1 M).filter (fun n=>n.primeFactorsList.length≤k)
  let L := log (M:ℝ)
  let C := exp (z*(1+log 4/log 2-log (log 2))+2/log 2)
  let D := log 4/(1-z)
  have lp : 0≤L := by dsimp [L]; linarith
  have fp (n : ℕ) : 0≤rankWeight z n := by unfold rankWeight; split <;> positivity
  have Fsub : F⊆V := by
    intro n hn
    have h := mem_Icc.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨by omega,by simpa using h.2⟩
  have markov : (fewFactors k M:ℝ)*z^k≤∑ n∈V,rankWeight z n := by
    change (F.card:ℝ)*z^k≤_
    calc
      _ = ∑ _n∈F,z^k := by simp
      _ ≤ ∑ n∈F,rankWeight z n := by
        apply sum_le_sum
        intro n hn
        have b := mem_filter.mp hn
        have np : n≠0 := by have := (mem_Icc.mp b.1).1; omega
        rw [rankWeight,if_neg np,← Real.rpow_natCast,← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge zp zl.le (by exact_mod_cast b.2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg Fsub (fun n _ _=>fp n)
  have logsmall : L≤2*(Nat.sqrt M:ℝ) := by
    have sq : (M:ℝ)≤((Nat.sqrt M:ℝ)+1)^2 := by
      exact_mod_cast (Nat.lt_succ_sqrt' M).le
    have h := Real.log_le_log (show 0<(M:ℝ) by positivity) sq
    rw [Real.log_pow] at h
    norm_num at h
    have e := Real.log_le_sub_one_of_pos (show 0<(Nat.sqrt M:ℝ)+1 by positivity)
    dsimp [L]
    linarith only [h,e]
  have small : (Nat.sqrt M:ℝ)*L≤2*(M:ℝ) := by
    have sq : (Nat.sqrt M:ℝ)*(Nat.sqrt M:ℝ)≤M := by exact_mod_cast Nat.sqrt_le M
    have h := mul_le_mul_of_nonneg_left logsmall (Nat.cast_nonneg (Nat.sqrt M))
    nlinarith only [h,sq]
  have point (n : ℕ) (hn : n∈V) :
      rankWeight z n*L≤(if n≤Nat.sqrt M then L else 0)+2*(rankWeight z n*log (n:ℝ)) := by
    have np : 0<n := (mem_Ioc.mp hn).1
    have ln : 0≤log (n:ℝ) := Real.log_nonneg (by exact_mod_cast np)
    by_cases h : n≤Nat.sqrt M
    · rw [if_pos h]
      have w : rankWeight z n≤1 := by
        rw [rankWeight,if_neg np.ne']
        exact pow_le_one₀ zp.le zl.le
      have q := mul_le_mul_of_nonneg_right w lp
      have e := mul_nonneg (fp n) ln
      linarith
    · rw [if_neg h,zero_add]
      have sq : (M:ℝ)≤(n:ℝ)^2 := by
        exact_mod_cast (Nat.sqrt_lt'.mp (lt_of_not_ge h)).le
      have l := Real.log_le_log (show 0<(M:ℝ) by positivity) sq
      rw [Real.log_pow] at l
      norm_num at l
      have e := mul_le_mul_of_nonneg_left l (fp n)
      dsimp [L]
      nlinarith only [e]
  have ind : (∑ n∈V,if n≤Nat.sqrt M then L else 0)=(Nat.sqrt M:ℝ)*L := by
    rw [← sum_filter]
    have eq : V.filter (fun n=>n≤Nat.sqrt M)=window 0 (Nat.sqrt M) := by
      ext n
      simp only [V,window,mem_filter,mem_Ioc,zero_add]
      have := Nat.sqrt_le_self M
      omega
    rw [eq]
    simp [window]
  have sum := sum_le_sum point
  rw [sum_add_distrib,← mul_sum,← sum_mul,ind] at sum
  have logbound := rank_weighted_log_sum z zp zl M
  have harmonic := rank_weighted_harmonic_bound z zp zl M hm
  change (∑ n∈V,rankWeight z n*log (n:ℝ))≤D*(M:ℝ)*(∑ n∈V,rankWeight z n/(n:ℝ)) at logbound
  change (∑ n∈V,rankWeight z n/(n:ℝ))≤C*L^z at harmonic
  have Dp : 0≤D := div_nonneg (Real.log_nonneg (by norm_num)) (sub_pos.mpr zl).le
  have hh := mul_le_mul_of_nonneg_left harmonic (mul_nonneg Dp (Nat.cast_nonneg M))
  have power : 1≤L^z := Real.one_le_rpow hl zp.le
  have base := mul_le_mul_of_nonneg_left power (show 0≤2*(M:ℝ) by positivity)
  have mk := mul_le_mul_of_nonneg_right markov lp
  change (fewFactors k M:ℝ)*z^k*L≤(2+2*D*C)*(M:ℝ)*L^z
  nlinarith only [mk,sum,small,logbound,hh,base]


/-- The uniform lower-tail bound (3.1), at the original real threshold. -/
theorem rank_few_factors_uniform (z : ℝ) (zp : 0<z) (zl : z<1) :
    ∃ C : ℝ, 0<C ∧ ∀ (k : ℕ) (y : ℝ), 3≤y →
      (fewFactors k (Nat.floor y):ℝ)/y≤C*z^(-(k:ℝ))*(log y)^(z-1) := by
  let K := 2+2*(log 4/(1-z))*exp (z*(1+log 4/log 2-log (log 2))+2/log 2)
  have Dp : 0≤log 4/(1-z) := div_nonneg (log_nonneg (by norm_num)) (sub_pos.mpr zl).le
  have Kp : 0<K := by dsimp [K]; positivity
  refine ⟨2*K,by positivity,?_⟩
  intro k y hy
  let q := Nat.floor y
  have yp : 0<y := by linarith
  have q3 : 3≤q := (Nat.le_floor_iff' (by decide : (3:ℕ)≠0)).mpr (by simpa using hy)
  have qr : (3:ℝ)≤q := by exact_mod_cast q3
  have qp : 0<(q:ℝ) := by linarith
  have qle : (q:ℝ)≤y := Nat.floor_le yp.le
  have qnext : y<(q:ℝ)+1 := Nat.lt_floor_add_one y
  have qsq : y≤(q:ℝ)^2 := by nlinarith only [qnext,qr,sq_nonneg ((q:ℝ)-3)]
  have logq : 1≤log (q:ℝ) := by
    apply (Real.le_log_iff_exp_le qp).mpr
    have e := Real.exp_one_lt_d9
    linarith only [e,qr]
  have ll : log (q:ℝ)≤log y := Real.log_le_log qp qle
  have lp : 0<log y := by linarith
  have upper : log y≤2*log (q:ℝ) := by
    have b := Real.log_le_log yp qsq
    rw [Real.log_pow] at b
    norm_num at b
    exact b
  have tail := rank_few_factors_log_bound z zp zl k q (by omega) logq
  change (fewFactors k q:ℝ)*z^k*log (q:ℝ)≤K*(q:ℝ)*(log (q:ℝ))^z at tail
  have scaled : (fewFactors k q:ℝ)*z^k*log y≤2*K*y*(log y)^z := calc
    _ ≤ (fewFactors k q:ℝ)*z^k*(2*log (q:ℝ)) :=
      mul_le_mul_of_nonneg_left upper (by positivity)
    _ = 2*((fewFactors k q:ℝ)*z^k*log (q:ℝ)) := by ring
    _ ≤ 2*(K*(q:ℝ)*(log (q:ℝ))^z) := mul_le_mul_of_nonneg_left tail (by norm_num)
    _ = 2*K*(q:ℝ)*(log (q:ℝ))^z := by ring
    _ ≤ _ := by
      have r := Real.rpow_le_rpow (show 0≤log (q:ℝ) by linarith) ll zp.le
      exact mul_le_mul (mul_le_mul_of_nonneg_left qle (by positivity)) r
        (Real.rpow_nonneg (by linarith) _) (by positivity)
  have pz : z^(-(k:ℝ))*z^k=1 := by
    rw [Real.rpow_neg zp.le,Real.rpow_natCast,inv_mul_cancel₀ (pow_pos zp k).ne']
  have pl : (log y)^(z-1)*log y=(log y)^z := by
    rw [←Real.rpow_add_one lp.ne']
    congr 1
    ring
  apply (div_le_iff₀ yp).mpr
  by_contra! bad
  have b := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right bad (pow_pos zp k)) lp
  have eq : (2*K*z^(-(k:ℝ))*(log y)^(z-1)*y)*z^k*log y=
      2*K*y*(log y)^z := calc
    _ = 2*K*y*(z^(-(k:ℝ))*z^k)*((log y)^(z-1)*log y) := by ring
    _ = _ := by rw [pz,pl,mul_one]
  rw [eq] at b
  exact (not_lt_of_ge scaled) b

end
end Erdos708
