import Erdos708.ArithmeticMoments
import Erdos708.Deficit

namespace Erdos708
open Finset Real
noncomputable section

def primeLogSum (N : ℕ) := ∑ p ∈ primesTo N, Real.log p / p

private def pot (x : ℝ) := (Real.log x + 2)/x

private theorem pot_diff (x : ℝ) (h : 2 ≤ x) :
    Real.log x / (x*(x-1)) ≤ pot (x-1) - pot x := by
  have p : 0 < x := by linarith
  have q : 0 < x-1 := by linarith
  have e := log_le_sub_one_of_pos (div_pos p q)
  rw [log_div p.ne' q.ne'] at e
  have u : (log x-log (x-1))*(x-1) ≤ 1 := by
    have r := mul_le_mul_of_nonneg_right e q.le
    rw [sub_mul (x/(x-1)),div_mul_cancel₀ _ q.ne'] at r
    linarith
  have b : log x-log (x-1) ≤ 1 := by
    by_contra neg
    have g := lt_of_not_ge neg
    nlinarith only [u,mul_lt_mul_of_pos_right g q,h]
  unfold pot
  rw [div_sub_div _ _ q.ne' p.ne',mul_comm (x-1) x]
  apply div_le_div_of_nonneg_right _ (mul_pos p q).le
  linarith

theorem prime_log_tail (N : ℕ) :
    (∑ p ∈ primesTo N, Real.log p / ((p:ℝ)*(p-1))) ≤ 2 := by
  have sub : primesTo N ⊆ Ico 2 (N+1) := fun p hp => mem_Ico.mpr
    ⟨(mem_filter.mp hp).2.two_le,mem_range.mp (mem_filter.mp hp).1⟩
  have pos (p : ℕ) (hp : p ∈ Ico 2 (N+1)) : (2:ℝ) ≤ p :=
    by exact_mod_cast (mem_Ico.mp hp).1
  have nz (p : ℕ) (hp : p ∈ Ico 2 (N+1)) (_ : p ∉ primesTo N) :
      0 ≤ Real.log p / ((p:ℝ)*(p-1)) :=
    div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (by linarith [pos p hp]))
  refine (sum_le_sum_of_subset_of_nonneg sub nz).trans ?_
  rcases N.eq_zero_or_pos with rfl|np
  · simp
  let f := fun n : ℕ => -pot ((n:ℝ)-1)
  have step (p : ℕ) (hp : p ∈ Ico 2 (N+1)) :
      Real.log p / ((p:ℝ)*(p-1)) ≤ f (p+1)-f p := by
    simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_sub_neg]
    exact pot_diff _ (pos p hp)
  refine (sum_le_sum step).trans ?_
  rw [sum_Ico_sub f (by omega)]
  have pn : 0 ≤ pot N := div_nonneg (by linarith [log_natCast_nonneg N]) (Nat.cast_nonneg _)
  have a : pot 1 = 2 := by simp [pot]
  simp only [f,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,add_sub_cancel_right]
  norm_num [a]
  linarith

private theorem log_decompose (N b : ℕ) (hb : b ∈ window 0 N) :
    Real.log b = ∑ p ∈ primesTo N, (b.factorization p:ℝ)*Real.log p := by
  have h : 0 < b ∧ b ≤ N := by simpa [window] using hb
  have sub : b.primeFactors ⊆ primesTo N := by
    intro p hp
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd h.1 dv).trans h.2)),pp⟩
  have eq : ∏ p ∈ primesTo N, p^b.factorization p = b := by
    have e : (∏ p ∈ b.primeFactors, p^b.factorization p) = b :=
      Nat.factorization_prod_pow_eq_self h.1.ne'
    refine Eq.trans ?_ e
    symm
    apply prod_subset sub
    intro p hp no
    have nd : ¬p ∣ b := fun dv => no (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hp).2,dv,h.1.ne'⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd nd]
  have cast : ∏ p ∈ primesTo N, (p:ℝ)^b.factorization p = (b:ℝ) := by exact_mod_cast eq
  have logs := Real.log_prod (primesTo N) (fun p => (p:ℝ)^b.factorization p)
    (fun p hp => pow_ne_zero _ (by exact_mod_cast (mem_filter.mp hp).2.ne_zero))
  rw [cast] at logs
  simpa only [Real.log_pow] using logs

private theorem mean_log (N : ℕ) (np : 0 < N) :
    Real.log N - 1 ≤ (∑ b ∈ window 0 N, Real.log b)/(N:ℝ) ∧
    (∑ b ∈ window 0 N, Real.log b)/(N:ℝ) ≤ Real.log N := by
  have nr : (0:ℝ) < N := by exact_mod_cast np
  have fact (n : ℕ) : ∑ b ∈ window 0 n, Real.log b = Real.log (n.factorial:ℝ) := by
    induction n with
    | zero => simp [window]
    | succ n ih =>
      have w : window 0 (n+1) = insert (n+1) (window 0 n) := by
        ext i
        simp [window]
        omega
      rw [w,sum_insert (by simp [window]),ih,Nat.factorial_succ,Nat.cast_mul,
        Real.log_mul (by positivity) (by positivity)]
  rw [fact]
  have l := Real.log_le_log (div_pos (pow_pos nr N) (by positivity))
    (Real.pow_div_factorial_le_exp N nr.le N)
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_exp] at l
  have u := Real.log_le_log (by positivity : (0:ℝ) < N.factorial)
    (by exact_mod_cast Nat.factorial_le_pow N : (N.factorial:ℝ) ≤ (N:ℝ)^N)
  rw [Real.log_pow] at u
  rw [le_div_iff₀ nr,div_le_iff₀ nr]
  constructor <;> linarith


/-- Bounded-error first Mertens estimate via the factorial, with an
explicit primorial bound on the floor error. -/
theorem prime_log_estimate (N : ℕ) (np : 0 < N) :
    log N - 3 ≤ primeLogSum N ∧ primeLogSum N ≤ log N + log 4 := by
  let V := window 0 N
  let P := primesTo N
  let v := fun (p : ℕ) => (∑ b ∈ V, (b.factorization p : ℝ))/(N:ℝ)
  have nr : (0:ℝ) < N := by exact_mod_cast np
  have prime (p : ℕ) (hp : p ∈ P) := (mem_filter.mp hp).2
  have mean : (∑ b ∈ V, log b)/(N:ℝ) = ∑ p ∈ P, v p * log p := by
    rw [sum_congr rfl (log_decompose N),sum_comm]
    simp only [v,V,P,div_eq_mul_inv,sum_mul,mul_right_comm _ (N:ℝ)⁻¹]
  have h := mean_log N np
  rw [mean] at h
  have est (p : ℕ) (hp : p ∈ P) :
      1/(p:ℝ)-1/(N:ℝ) ≤ v p ∧ v p ≤ 1/((p:ℝ)-1) := by
    have pp := prime p hp
    have bd (b : ℕ) (hb : b ∈ V) : 0 < b ∧ b ≤ N := by simpa [V,window] using hb
    have cap (b : ℕ) (hb : b ∈ V) := (Nat.factorization_lt p (bd b hb).1.ne').le.trans (bd b hb).2
    refine ⟨(canonical_multiple_density N p np pp.pos).1.trans ?_,
      (canonical_valuation_first_moment N p N np pp cap).2.trans (reciprocal_layers_le p N pp)⟩
    refine div_le_div_of_nonneg_right ?_ nr.le
    rw [countLevel,← sum_boole]
    refine sum_le_sum fun b hb => ?_
    by_cases dv : p ∣ b
    · rw [if_pos dv]
      have one : 1 ≤ b.factorization p :=
        (pp.pow_dvd_iff_le_factorization (bd b hb).1.ne').mp (by simpa)
      exact_mod_cast one
    · rw [if_neg dv]
      exact Nat.cast_nonneg _
  have hi (p : ℕ) (hp : p ∈ P) : v p * log p ≤
      log p / p + log p / ((p:ℝ)*(p-1)) := by
    refine (mul_le_mul_of_nonneg_right (est p hp).2 (log_natCast_nonneg _)).trans_eq ?_
    have pr : (1:ℝ) < p := by exact_mod_cast (prime p hp).one_lt
    have pp := sub_pos.mpr pr
    field_simp
    ring
  have lo (p : ℕ) (hp : p ∈ P) :
      log p / p ≤ v p * log p + log p / N := by
    have z := mul_le_mul_of_nonneg_right (est p hp).1 (log_natCast_nonneg p)
    simp only [div_eq_mul_inv] at z ⊢
    linarith only [z]
  have theta : (∑ p ∈ P, log p / N) ≤ log 4 := by
    have bound := primorial_le_4_pow N
    have upper : (∏ p ∈ P, (p:ℝ)) ≤ (4:ℝ)^N := by
      rw [← Nat.cast_prod]
      exact_mod_cast bound
    have pos (p : ℕ) (hp : p ∈ P) : (0:ℝ) < p := by exact_mod_cast (prime p hp).pos
    have l := log_le_log (prod_pos pos) upper
    rw [Real.log_prod _ _ (fun p hp => (pos p hp).ne'),Real.log_pow] at l
    simp only [div_eq_mul_inv,← sum_mul]
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ nr).mpr (by rw [mul_comm]; exact l)
  have a := sum_le_sum hi
  have b := sum_le_sum lo
  rw [sum_add_distrib] at a b
  unfold primeLogSum
  change log N - 3 ≤ (∑ p ∈ P, log p / p) ∧ (∑ p ∈ P, log p / p) ≤ _
  have tail := prime_log_tail N
  change (∑ p ∈ P, log p / ((p:ℝ)*(p-1))) ≤ 2 at tail
  constructor <;> linarith only [h.1,h.2,a,b,tail,theta]


private theorem prime_sum_step (n : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ primesTo (n+1), f p) =
      (∑ p ∈ primesTo n, f p) + if (n+1).Prime then f (n+1) else 0 := by
  classical
  have absent : n+1 ∉ primesTo n := by simp [primesTo]
  by_cases h : (n+1).Prime
  · have e : primesTo (n+1) = insert (n+1) (primesTo n) := by
      ext p
      simp only [primesTo,mem_filter,mem_range,mem_insert]
      constructor
      · rintro ⟨b,hp⟩
        by_cases q : p=n+1
        · exact Or.inl q
        · exact Or.inr ⟨by omega,hp⟩
      · rintro (rfl|⟨b,hp⟩)
        · exact ⟨by omega,h⟩
        · exact ⟨by omega,hp⟩
    rw [e,sum_insert absent,if_pos h,add_comm]
  · have e : primesTo (n+1) = primesTo n := by
      ext p
      simp only [primesTo,mem_filter,mem_range]
      constructor
      · rintro ⟨b,hp⟩
        refine ⟨?_,hp⟩
        by_contra q
        have eq : p=n+1 := by omega
        exact h (eq ▸ hp)
      · rintro ⟨b,hp⟩
        exact ⟨by omega,hp⟩
    rw [e,if_neg h,add_zero]

private def primeRecipSum (N : ℕ) : ℝ := ∑ p ∈ primesTo N, 1/(p:ℝ)

private theorem prime_reciprocal_potential (N : ℕ) (hn : 2 ≤ N) :
    primeRecipSum N ≤ log (log N) +
      (log 4/log 2-log (log 2)) + (primeLogSum N-log 4)/log N := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases h : 2 ≤ n
    · have ap : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
      have bp : 0 < log ((n+1:ℕ):ℝ) :=
        log_pos (by exact_mod_cast (show 1<n+1 by omega))
      have ab : log (n:ℝ) ≤ log ((n+1:ℕ):ℝ) :=
        log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
      let a := log (n:ℝ)
      let b := log ((n+1:ℕ):ℝ)
      let X := primeLogSum n-log 4
      have gap : 0 ≤ 1/a-1/b := sub_nonneg.mpr
        (div_le_div_of_nonneg_left (by norm_num) ap ab)
      have ax : X ≤ a := by
        dsimp [X,a]
        linarith only [(prime_log_estimate n (by omega)).2]
      have m := mul_le_mul_of_nonneg_right ax gap
      have e := log_le_sub_one_of_pos (div_pos ap bp)
      rw [log_div ap.ne' bp.ne'] at e
      change log a-log b ≤ a/b-1 at e
      have eq : a*(1/a-1/b)=1-a/b := by
        field_simp [show a ≠ 0 from ap.ne',show b ≠ 0 from bp.ne'] <;> ring
      rw [eq] at m
      have mm : X/a ≤ X/b+log b-log a := by
        rw [mul_sub] at m
        simp only [mul_one_div] at m
        linarith only [m,e]
      have inc : primeRecipSum (n+1)-primeRecipSum n =
          (primeLogSum (n+1)-primeLogSum n)/b := by
        unfold primeRecipSum primeLogSum
        rw [prime_sum_step n (fun p => (1:ℝ)/p),
          prime_sum_step n (fun p => log p/p)]
        by_cases q : (n+1).Prime
        · simp only [if_pos q,add_sub_cancel_left]
          change 1/((n+1:ℕ):ℝ) = (b/((n+1:ℕ):ℝ))/b
          have bn : b ≠ 0 := bp.ne'
          rw [div_right_comm b _ b,div_self bn]
        · simp [q]
      have old := ih h
      change primeRecipSum n ≤ log a+(log 4/log 2-log (log 2))+X/a at old
      change primeRecipSum (n+1) ≤ log b+(log 4/log 2-log (log 2))+
        (primeLogSum (n+1)-log 4)/b
      rw [sub_div] at inc
      dsimp [X] at mm old
      simp only [sub_div] at mm old ⊢
      linarith only [inc,mm,old]
    · have e : n=1 := by omega
      subst n
      have P : primesTo 2 = {2} := by decide
      have l : log (2:ℝ) ≠ 0 := (log_pos (by norm_num : (1:ℝ)<2)).ne'
      have eq : log 4/log 2+(log 2/2-log 4)/log 2=(1:ℝ)/2 := by
        field_simp [l] <;> ring
      norm_num [primeRecipSum,primeLogSum,P] <;> linarith only [eq]

/-- The bounded-error first Mertens estimate implies the required
reciprocal-prime upper estimate by discrete partial summation. -/
theorem prime_reciprocal_loglog_upper (N : ℕ) (hn : 2 ≤ N) :
    (∑ p ∈ primesTo N, 1/(p:ℝ)) ≤ log (log N) +
      (1+log 4/log 2-log (log 2)) := by
  have lp : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  have a := prime_reciprocal_potential N hn
  have b : (primeLogSum N-log 4)/log N ≤ 1 :=
    (div_le_one lp).mpr (by linarith only [(prime_log_estimate N (by omega)).2])
  change primeRecipSum N ≤ _
  linarith only [a,b]

/-- The lower half of the Mertens product comparison needed by the
uniform short-window sieve (2). The constant is absolute and explicit. -/
theorem prime_mertens_product_lower (N : ℕ) (hn : 2 ≤ N) :
    1/log (N:ℝ) ≤
      exp (1+log 4/log 2-log (log 2)+2/log 2) *
        ∏ p ∈ primesTo N, (1-1/(p:ℝ)) := by
  let P := primesTo N
  have l2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have ln : 0 < log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  have pt (p : ℕ) (hp : p ∈ P) : (2:ℝ) ≤ p :=
    by exact_mod_cast (mem_filter.mp hp).2.two_le
  have fp (p : ℕ) (hp : p ∈ P) : 0 < 1-1/(p:ℝ) := by
    have pr := pt p hp
    have d : 1/(p:ℝ)<1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have point (p : ℕ) (hp : p ∈ P) :
      -log (1-1/(p:ℝ)) ≤ 1/(p:ℝ)+log p/((p:ℝ)*(p-1))/log 2 := by
    have pr := pt p hp
    have pp : 0 < (p:ℝ) := by linarith
    have pm : 0 < (p:ℝ)-1 := by linarith
    have z := log_le_sub_one_of_pos (inv_pos.mpr (fp p hp))
    rw [log_inv] at z
    have eq : (1-1/(p:ℝ))⁻¹-1=1/(p:ℝ)+1/((p:ℝ)*(p-1)) := by
      have nz := (fp p hp).ne'
      field_simp [pp.ne',pm.ne',nz] <;> ring
    rw [eq] at z
    have l := log_le_log (by norm_num : (0:ℝ)<2) pr
    have e : 1/((p:ℝ)*(p-1)) ≤ log p/((p:ℝ)*(p-1))/log 2 := by
      apply (le_div_iff₀ l2).mpr
      rw [div_mul_eq_mul_div,one_mul]
      exact div_le_div_of_nonneg_right l (mul_pos pp pm).le
    linarith only [z,e]
  have sum := sum_le_sum point
  rw [sum_neg_distrib,sum_add_distrib] at sum
  simp only [div_eq_mul_inv,← sum_mul] at sum
  have tail := div_le_div_of_nonneg_right (prime_log_tail N) l2.le
  have recip := prime_reciprocal_loglog_upper N hn
  have logs := log_prod P (fun p => 1-1/(p:ℝ)) (fun p hp => (fp p hp).ne')
  have prodp := prod_pos fp
  change (∑ p ∈ P, 1/(p:ℝ)) ≤ _ at recip
  change (∑ p ∈ P, log p/((p:ℝ)*(p-1)))/log 2 ≤ _ at tail
  have bd : -log (log N) ≤ (1+log 4/log 2-log (log 2)+2/log 2) +
      log (∏ p ∈ P, (1-1/(p:ℝ))) := by
    simp only [div_eq_mul_inv] at tail recip logs ⊢
    linarith only [sum,tail,recip,logs]
  have ex := exp_le_exp.mpr bd
  rw [exp_neg,exp_log ln,exp_add,exp_log prodp] at ex
  simpa only [one_div] using ex


private def primeMertensError (n : ℕ) : ℝ :=
  primeRecipSum n-primeLogSum n/log n-log (log n)

private theorem prime_mertens_error_step (n : ℕ) (hn : 2 ≤ n) :
    |primeMertensError (n+1)-primeMertensError n| ≤
      4*(1/log (n:ℝ)-1/log ((n+1:ℕ):ℝ)) := by
  let a := log (n:ℝ)
  let b := log ((n+1:ℕ):ℝ)
  let g := 1/a-1/b
  let A := primeLogSum n
  have np : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have np1 : (0:ℝ)<((n+1:ℕ):ℝ) := by positivity
  have ap : 0<a := log_pos (by exact_mod_cast (show 1<n by omega))
  have bp : 0<b := log_pos (by exact_mod_cast (show 1<n+1 by omega))
  have ab : a≤b := log_le_log np (by exact_mod_cast Nat.le_succ n)
  have gn : 0≤g := sub_nonneg.mpr (div_le_div_of_nonneg_left (by norm_num) ap ab)
  have diff : b-a≤1 := by
    have e := log_le_sub_one_of_pos (div_pos np1 np)
    rw [log_div np1.ne' np.ne'] at e
    change b-a≤((n+1:ℕ):ℝ)/n-1 at e
    have q : ((n+1:ℕ):ℝ)/n-1=1/(n:ℝ) := by
      push_cast
      field_simp [np.ne'] <;> ring
    rw [q] at e
    exact e.trans ((div_le_one np).mpr (by exact_mod_cast (show 1≤n by omega)))
  have lo : a*g≤log b-log a := by
    have e := log_le_sub_one_of_pos (div_pos ap bp)
    rw [log_div ap.ne' bp.ne'] at e
    have q : a*g=1-a/b := by
      dsimp [g]
      field_simp [ap.ne',bp.ne'] <;> ring
    rw [q]
    linarith only [e]
  have hi : log b-log a≤b*g := by
    have e := log_le_sub_one_of_pos (div_pos bp ap)
    rw [log_div bp.ne' ap.ne'] at e
    have q : b*g=b/a-1 := by
      dsimp [g]
      field_simp [ap.ne',bp.ne'] <;> ring
    rwa [q]
  have al : a-3≤A := (prime_log_estimate n (by omega)).1
  have au : A≤a+3 := by
    have e := (prime_log_estimate n (by omega)).2
    have q := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    dsimp [A,a]
    linarith only [e,q]
  have inc : primeRecipSum (n+1)-primeRecipSum n =
      (primeLogSum (n+1)-primeLogSum n)/b := by
    unfold primeRecipSum primeLogSum
    rw [prime_sum_step n (fun p => (1:ℝ)/p),
      prime_sum_step n (fun p => log p/p)]
    by_cases q : (n+1).Prime
    · simp only [if_pos q,add_sub_cancel_left]
      change 1/((n+1:ℕ):ℝ) = (b/((n+1:ℕ):ℝ))/b
      have bn : b ≠ 0 := bp.ne'
      rw [div_right_comm b _ b,div_self bn]
    · simp [q]
  have step : primeMertensError (n+1)-primeMertensError n =
      A*g-(log b-log a) := by
    unfold primeMertensError
    change primeRecipSum (n+1)-primeLogSum (n+1)/b-log b -
      (primeRecipSum n-primeLogSum n/a-log a) = _
    rw [sub_div] at inc
    dsimp [A,g]
    rw [mul_sub]
    simp only [mul_one_div]
    linarith only [inc]
  change |primeMertensError (n+1)-primeMertensError n|≤4*g
  rw [step]
  apply abs_le.mpr
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_right al gn,
      mul_le_mul_of_nonneg_right diff gn,hi]
  · nlinarith only [mul_le_mul_of_nonneg_right au gn,lo,gn]

private theorem prime_mertens_error_interval (L M : ℕ) (hl : 2≤L) (hm : L≤M) :
    |primeMertensError M-primeMertensError L| ≤
      4*(1/log (L:ℝ)-1/log (M:ℝ)) := by
  induction M with
  | zero => omega
  | succ n ih =>
    by_cases h : L≤n
    · have a := ih h
      have b := prime_mertens_error_step n (by omega)
      have e := abs_sub_le (primeMertensError (n+1)) (primeMertensError n) (primeMertensError L)
      linarith only [a,b,e]
    · have e : n+1=L := by omega
      change |primeMertensError (n+1)-primeMertensError L|≤_
      rw [e,sub_self,abs_zero,sub_self,mul_zero]

/-- A quantitative reciprocal-prime band comparison. In particular,
for fixed positive exponents the mass of a power band converges to
the logarithm of the exponent ratio, as used in §4.1–4.2. -/
theorem prime_reciprocal_band_estimate (L M : ℕ) (hl : 2≤L) (hm : L≤M) :
    |(∑ p ∈ primesTo M, 1/(p:ℝ))-(∑ p ∈ primesTo L, 1/(p:ℝ)) -
      (log (log M)-log (log L))| ≤ 10/log (L:ℝ) := by
  let a := log (L:ℝ)
  let b := log (M:ℝ)
  have ap : 0<a := log_pos (by exact_mod_cast (show 1<L by omega))
  have bp : 0<b := log_pos (by exact_mod_cast (show 1<M by omega))
  have ab : a≤b := log_le_log (by positivity) (by exact_mod_cast hm)
  have inv : 1/b≤1/a := div_le_div_of_nonneg_left (by norm_num) ap ab
  have e := prime_mertens_error_interval L M hl hm
  change |primeMertensError M-primeMertensError L|≤4*(1/a-1/b) at e
  have est (n : ℕ) (hn : 2≤n) : |primeLogSum n/log n-1|≤3/log n := by
    have lp : 0<log (n:ℝ) := log_pos (by exact_mod_cast (show 1<n by omega))
    have h := prime_log_estimate n (by omega)
    have q := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)
    apply abs_le.mpr
    constructor
    · have z : (log (n:ℝ)-3)/log n≤primeLogSum n/log n :=
        div_le_div_of_nonneg_right h.1 lp.le
      rw [sub_div,div_self lp.ne'] at z
      linarith only [z]
    · have z : primeLogSum n/log n≤(log (n:ℝ)+3)/log n :=
        div_le_div_of_nonneg_right (by linarith only [h.2,q]) lp.le
      rw [add_div,div_self lp.ne'] at z
      linarith only [z]
  have x := est M (by omega)
  have y := est L hl
  change |primeLogSum M/b-1|≤3/b at x
  change |primeLogSum L/a-1|≤3/a at y
  change |primeRecipSum M-primeRecipSum L-(log b-log a)|≤10/a
  have eq : primeRecipSum M-primeRecipSum L-(log b-log a) =
      (primeMertensError M-primeMertensError L) +
        (primeLogSum M/b-1)-(primeLogSum L/a-1) := by
    unfold primeMertensError
    change _ = (primeRecipSum M-primeLogSum M/b-log b-
      (primeRecipSum L-primeLogSum L/a-log a))+_ - _
    ring
  rw [eq]
  have q := abs_add_le (primeMertensError M-primeMertensError L+
    (primeLogSum M/b-1)) (-(primeLogSum L/a-1))
  rw [abs_neg,← sub_eq_add_neg] at q
  have t := abs_add_le (primeMertensError M-primeMertensError L) (primeLogSum M/b-1)
  simp only [div_eq_mul_inv] at e x y inv q t ⊢
  linarith only [q,t,e,x,y,inv,inv_nonneg.mpr bp.le]

end
end Erdos708
