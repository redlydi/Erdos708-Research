import Erdos708.PrimeLog
import Erdos708.DivisorExpansion
import Erdos708.Cap
import Erdos708.WeightedStability

namespace Erdos708
open Finset Real
noncomputable section

def cappedLoad (P : Finset ℕ) (w : ℕ → ℕ → ℝ) (b : ℕ) :=
  ∑ p ∈ P, w p (b.factorization p)

def priceLayer (w : ℕ → ℝ) : ℕ → ℝ
  | 0 => w 0
  | j+1 => w (j+1) - w j

def priceMass (w : ℕ → ℕ → ℝ) (J p : ℕ) :=
  ∑ j ∈ range (J+1), priceLayer (w p) j / (p:ℝ)^j

private theorem layer_pos (f : ℕ → ℝ) (z : 0 ≤ f 0) (h : Monotone f) (j : ℕ) :
    0 ≤ priceLayer f j := by
  cases j with
  | zero => exact z
  | succ j => exact sub_nonneg.mpr (h (Nat.le_succ j))

private theorem layer_sum (f : ℕ → ℝ) (j : ℕ) : ∑ k ∈ range (j+1), priceLayer f k = f j := by
  induction j with
  | zero => simp [priceLayer]
  | succ j ih => rw [sum_range_succ,ih,priceLayer]; ring

private theorem expand_price (b p J : ℕ) (bp : b ≠ 0) (pp : p.Prime)
    (cap : b.factorization p ≤ J) (w : ℕ → ℝ) :
    (∑ j ∈ range (J+1), if p^j ∣ b then priceLayer w j else 0) = w (b.factorization p) := by
  rw [← sum_filter]
  have eq : (range (J+1)).filter (fun j => p^j ∣ b) = range (b.factorization p+1) := by
    ext j
    simp only [mem_filter,mem_range,pp.pow_dvd_iff_le_factorization bp]
    omega
  rw [eq,layer_sum]

private theorem layer_product (M J : ℕ) (P : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (mp : 0 < M) (mj : M ≤ J) (primes : ∀ p ∈ P, p.Prime)
    (zero : ∀ p ∈ P, 0 ≤ w p 0) (mono : ∀ p ∈ P, Monotone (w p)) :
    (∑ b ∈ window 0 M, ∏ p ∈ P, w p (b.factorization p))/M ≤ ∏ p ∈ P, priceMass w J p := by
  refine le_trans (le_of_eq ?_) (canonical_divisor_layer_product M P (fun _ => J)
    (fun p => priceLayer (w p)) mp primes
    (fun p hp j _ => layer_pos _ (zero p hp) (mono p hp) j))
  congr 1
  apply sum_congr rfl
  intro b hb
  have bh : 0 < b ∧ b ≤ M := by simpa [window] using hb
  exact prod_congr rfl fun p hp => (expand_price b p J bh.1.ne' (primes p hp)
    ((Nat.factorization_lt p bh.1.ne').le.trans (bh.2.trans mj)) _).symm

/-- The slow-density report, §2 (2), for any monotone capped price per
prime base. J may be any common cutoff beyond the valuations on the bank. -/
theorem capped_exponential_moment (M J : ℕ) (P : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (mp : 0 < M) (mj : M ≤ J) (primes : ∀ p ∈ P, p.Prime)
    (zero : ∀ p ∈ P, w p 0 = 0) (mono : ∀ p ∈ P, Monotone (w p))
    (cap : ∀ p ∈ P, ∀ j, w p j ≤ 1) :
    (∑ b ∈ window 0 M, exp (cappedLoad P w b))/M ≤
      exp (exp 1 * ∑ p ∈ P, priceMass w J p) := by
  let e := fun p j => exp (w p j)
  have mo (p : ℕ) (hp : p ∈ P) : Monotone (e p) :=
    fun _ _ le => exp_le_exp.mpr (mono p hp le)
  simp only [cappedLoad,exp_sum,mul_sum]
  refine (layer_product M J P e mp mj primes (fun p _ => (exp_pos _).le) mo).trans ?_
  apply prod_le_prod
  · exact fun p hp => sum_nonneg fun j _ => div_nonneg
      (layer_pos (e p) (exp_pos _).le (mo p hp) _) (by positivity)
  intro p hp
  have step (j : ℕ) : priceLayer (e p) (j+1) ≤ exp 1 * priceLayer (w p) (j+1) := by
    let x := w p j
    let y := w p (j+1)
    have a := mul_le_mul_of_nonneg_right (add_one_le_exp (x-y)) (exp_pos y).le
    rw [← exp_add,sub_add_cancel] at a
    have b := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (cap p hp (j+1)))
      (sub_nonneg.mpr (mono p hp (Nat.le_succ j)))
    change exp y-exp x ≤ exp 1*(y-x)
    change exp y*(y-x) ≤ _ at b
    linarith only [a,b]
  refine le_trans ?_ (add_one_le_exp _)
  unfold priceMass
  rw [sum_range_succ',sum_range_succ',mul_add]
  simp only [priceLayer,zero p hp,e,exp_zero,pow_zero,div_one,mul_zero,add_zero]
  rw [mul_sum]
  apply add_le_add_right
  apply sum_le_sum
  intro j _
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (step j) (by positivity)


theorem capped_moments (M J : ℕ) (P : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (mp : 0 < M) (mj : M ≤ J) (primes : ∀ p ∈ P, p.Prime)
    (zero : ∀ p ∈ P, w p 0 = 0) (mono : ∀ p ∈ P, Monotone (w p))
    (cap : ∀ p ∈ P, ∀ j, w p j ≤ 1) :
    let μ := ∑ p ∈ P, priceMass w J p
    let Z := cappedLoad P w
    μ-(P.card:ℝ)/M ≤ (∑ b ∈ window 0 M, Z b)/M ∧
      (∑ b ∈ window 0 M, (Z b)^2)/M ≤ μ^2+μ := by
  classical
  let V := window 0 M
  let X := fun p (b : ℕ) => w p (b.factorization p)
  let u := priceMass w J
  have pos (p : ℕ) (hp : p ∈ P) := (zero p hp).ge
  have up (p : ℕ) (hp : p ∈ P) : 0 ≤ u p :=
    sum_nonneg fun j _ => div_nonneg (layer_pos _ (pos p hp) (mono p hp) _) (by positivity)
  have lower (p : ℕ) (hp : p ∈ P) :
      u p - 1/(M:ℝ) ≤ (∑ b ∈ V, X p b)/M := by
    let a := priceLayer (w p)
    have expan (b : ℕ) (hb : b ∈ V) : X p b =
        ∑ j ∈ range (J+1), if p^j ∣ b then a j else 0 := by
      have h : 0 < b ∧ b ≤ M := by simpa [V,window] using hb
      exact (expand_price b p J h.1.ne' (primes p hp)
        ((Nat.factorization_lt p h.1.ne').le.trans (h.2.trans mj)) _).symm
    have layer (j : ℕ) (_ : j ∈ range (J+1)) :
        a j/(p:ℝ)^j - a j/M ≤ (∑ b ∈ V, if p^j ∣ b then a j else 0)/M := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have h := mul_le_mul_of_nonneg_right
        (canonical_multiple_density M (p^j) mp (pow_pos (primes p hp).pos _)).1
        (show 0 ≤ a j from layer_pos _ (pos p hp) (mono p hp) _)
      rw [Nat.cast_pow] at h
      change _ ≤ (countLevel V (p^j):ℝ)*a j/M
      simp only [div_eq_mul_inv, V] at h ⊢
      linarith only [h]
    rw [sum_congr rfl expan,sum_comm]
    have h := sum_le_sum layer
    rw [sum_sub_distrib] at h
    have total : ∑ j ∈ range (J+1), a j = w p J := layer_sum _ _
    have loss := div_le_div_of_nonneg_right (cap p hp J) (Nat.cast_nonneg (α := ℝ) M)
    refine (sub_le_sub_left loss (u p)).trans ?_
    rw [← total]
    simp only [div_eq_mul_inv,sum_mul] at h ⊢
    exact h
  have pair (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) :
      (∑ b ∈ V, X p b * X q b)/M ≤ u p * u q + if p = q then u p else 0 := by
    have use (T : Finset ℕ) (sub : T ⊆ P) := layer_product M J T w mp mj
      (fun p h => primes p (sub h)) (fun p h => pos p (sub h)) (fun p h => mono p (sub h))
    by_cases e : p = q
    · subst q
      rw [if_pos rfl]
      have one : (∑ b ∈ V, X p b)/M ≤ u p := by
        simpa [V,X,u] using use {p} (singleton_subset_iff.mpr hp)
      refine le_trans ?_ (one.trans (le_add_of_nonneg_left (mul_nonneg (up p hp) (up p hp))))
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply sum_le_sum
      intro b _
      exact mul_le_of_le_one_right ((pos p hp).trans (mono p hp (Nat.zero_le _))) (cap p hp _)
    · simpa [V,X,u,e] using use {p,q} (insert_subset hp (singleton_subset_iff.mpr hq))
  constructor
  · dsimp only [cappedLoad]
    rw [sum_comm]
    have h := sum_le_sum lower
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at h
    simpa only [div_eq_mul_inv,one_mul,sum_mul,u,V,X] using h
  · have h := sum_le_sum fun p hp => sum_le_sum (pair p hp)
    have diag (p : ℕ) (hp : p ∈ P) : (∑ q ∈ P, if p = q then u p else 0) = u p :=
      by simp [hp]
    simp only [sum_add_distrib,← mul_sum,← sum_mul] at h
    rw [sum_congr rfl diag] at h
    refine le_trans ?_ (h.trans_eq (by rw [pow_two]))
    apply le_of_eq
    simp only [cappedLoad,pow_two]
    simp_rw [sum_mul_sum]
    rw [sum_comm]
    simp only [div_eq_mul_inv,sum_mul,V,X]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]


/-- Absolute mean bound and entropy estimate of §2, for every truncation
J ≥ M. For w(p,j) = min(j z_p,1) one may take J beyond the last nonzero
increment for every base, without changing the canonical load. -/
theorem capped_mean_and_entropy (M J s : ℕ) (A P : Finset ℕ) (w : ℕ → ℕ → ℝ)
    (mp : 0 < M) (mj : M ≤ J) (primes : ∀ p ∈ P, p.Prime)
    (size : P.card ≤ M) (zero : ∀ p ∈ P, w p 0 = 0) (mono : ∀ p ∈ P, Monotone (w p))
    (cap : ∀ p ∈ P, ∀ j, w p j ≤ 1) (bank : A ⊆ window 0 M)
    (half : 2*A.card ≤ M) (good : 0 ≤ objective A (window s M) (cappedLoad P w)) :
    (∑ p ∈ P, priceMass w J p) ≤ 8 ∧
    ∀ C ⊆ window 0 M, C.Nonempty →
      (∑ b ∈ C, cappedLoad P w b) ≤
        C.card * log (exp (exp 1 * 8) * M / C.card) := by
  let μ := ∑ p ∈ P, priceMass w J p
  let Z := cappedLoad P w
  let V := window 0 M
  let I := window s M
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  have card : V.card = M := by simp [V,window]
  have dom : (∑ b ∈ V, Z b) ≤ ∑ b ∈ I, Z b := by
    unfold Z cappedLoad
    rw [sum_comm,sum_comm (s := I)]
    refine sum_le_sum fun p hp => ?_
    have hv (b : ℕ) (hb : b ∈ V) : 0 < b ∧ b ≤ M := by simpa [V,window] using hb
    have hi (b : ℕ) (hb : b ∈ I) : 0 < b := by have := (mem_Ioc.mp hb).1; omega
    simpa only [zero p hp,sub_zero] using monotone_valuation_transfer (primes p hp) hv hi
      (whole_window_covers s hv) (w p) (mono p hp)
  obtain ⟨mean,moment⟩ := capped_moments M J P w mp mj primes zero mono cap
  change μ - (P.card:ℝ)/M ≤ (∑ b ∈ V, Z b)/M at mean
  change (∑ b ∈ V, Z b^2)/M ≤ μ^2+μ at moment
  have bound : μ ≤ 8 := by
    by_contra neg
    have big := lt_of_not_ge neg
    have floor : (P.card:ℝ)/M ≤ 1 := (div_le_one mr).mpr (by exact_mod_cast size)
    have lower := (half_density_moment_inequalities A V I Z μ 1 bank
      (card_pos.mp (by rwa [card])) (by simp [card,I,window]) (by rwa [card]) dom good
      (by rw [card]; linarith only [floor,mean]) (by rw [card]; linarith only [moment,big])).1
    rw [card] at lower
    have square : (∑ b ∈ A, Z b)^2 ≤ ((M:ℝ)/2) * ∑ b ∈ V, (Z b)^2 := by
      have ca := sum_mul_sq_le_sq_mul_sq A Z (fun _ => (1 : ℝ))
      simp only [mul_one,one_pow,sum_const,nsmul_eq_mul,mul_one] at ca
      rw [mul_comm] at ca
      have hf : 2*(A.card:ℝ) ≤ M := by exact_mod_cast half
      exact ca.trans (mul_le_mul (by linarith only [hf])
        (sum_le_sum_of_subset_of_nonneg bank (fun b _ _ => sq_nonneg (Z b)))
        (sum_nonneg fun b _ => sq_nonneg (Z b)) (by positivity))
    have h : (μ-(1+1))^2 ≤ (μ^2+μ)/2 := by
      refine (pow_le_pow_left₀ (by linarith only [big] : 0 ≤ μ-(1+1)) lower 2).trans ?_
      rw [div_pow]
      refine (div_le_div_of_nonneg_right square (sq_nonneg _)).trans ?_
      calc
        _ = ((∑ b ∈ V, Z b^2)/M)/2 := by field_simp; ring
        _ ≤ _ := div_le_div_of_nonneg_right moment (by norm_num)
    linarith only [h,mul_pos (sub_pos.mpr big) (show 0 < μ-1 by linarith)]
  refine ⟨bound,?_⟩
  intro C sub ne
  have u := (capped_exponential_moment M J P w mp mj primes zero mono cap).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left bound (exp_pos 1).le))
  have total : (∑ b ∈ V, exp (1*Z b)) ≤ exp (exp 1 * 8)*V.card := by
    simp only [one_mul,card]
    exact (div_le_iff₀ mr).mp u
  simpa only [div_one,card] using deleted_load_le_log_moment C V sub ne Z 1 _ one_pos total

/-- §3, local factor for the positive divisor expansion of h^(1/V). -/
theorem slow_smooth_local_mass (p J : ℕ) (V : ℝ)
    (pp : p.Prime) (vl : 20 ≤ V) (pl : log p ≤ V) :
    priceMass (fun q j => exp (log q / V)^j) J p ≤
      exp (4*exp 1/V * (log p / p)) := by
  let x := exp (log p / V)
  have pr : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
  have po : (0:ℝ) < p := by linarith
  have vp : 0 < V := by linarith
  have lp : 0 ≤ log p := log_nonneg (by linarith)
  have xl : 1 ≤ x := one_le_exp_iff.mpr (div_nonneg lp vp.le)
  have xu : x ≤ exp 1 := exp_le_exp.mpr ((div_le_iff₀ vp).mpr (by linarith))
  have sq : x^2 ≤ (p:ℝ) := by
    dsimp [x]
    rw [sq, ← exp_add]
    exact (le_log_iff_exp_le po).mp (by
      rw [← add_div, div_le_iff₀ vp]
      nlinarith)
  have gap : (p:ℝ)/4 ≤ (p:ℝ)-x := by
    nlinarith [sq_nonneg (x-1)]
  have ex : x-1 ≤ exp 1*(log p/V) := by
    have a := mul_le_mul_of_nonneg_right (add_one_le_exp (-(log p/V))) (exp_pos (log p/V)).le
    rw [← exp_add,neg_add_cancel,exp_zero] at a
    change _ ≤ (1:ℝ) at a
    dsimp [x] at xu ⊢
    nlinarith [mul_le_mul_of_nonneg_right xu (div_nonneg lp vp.le)]
  let w := fun (q j : ℕ) => exp (log q/V)^j
  have ident (k : ℕ) :
      ((p:ℝ)-x)*(priceMass w k p-1) = (x-1)*(1-(x/(p:ℝ))^k) := by
    induction k with
    | zero => simp [priceMass,priceLayer,w]
    | succ k ih =>
      have step : priceMass w (k+1) p = priceMass w k p +
          (x^(k+1)-x^k)/(p:ℝ)^(k+1) := by
        unfold priceMass
        rw [sum_range_succ]
        rfl
      rw [step,add_sub_right_comm,mul_add,ih,div_pow,div_pow,pow_succ,pow_succ]
      field_simp <;> ring
  by_cases lo : 1 ≤ priceMass w J p
  · have bd := mul_le_mul_of_nonneg_right gap (sub_nonneg.mpr lo)
    rw [ident J] at bd
    have b : (p:ℝ)/4*(priceMass w J p-1) ≤ exp 1*(log p/V) := by
      refine bd.trans (le_trans ?_ ex)
      exact mul_le_of_le_one_right (sub_nonneg.mpr xl)
        (sub_le_self _ (pow_nonneg (div_nonneg (by linarith) po.le) _))
    refine le_trans ?_ (add_one_le_exp _)
    change priceMass w J p ≤ 4*exp 1/V * (log p / p) + 1
    rw [← mul_div_assoc] at b
    have bb := (le_div_iff₀ vp).mp b
    rw [div_mul_div_comm, ← sub_le_iff_le_add, le_div_iff₀ (mul_pos vp po)]
    linarith only [bb]
  · exact (le_of_not_ge lo).trans (one_le_exp_iff.mpr (by positivity))

/-- §3, uniform moment of the full small-prime part on the canonical interval. -/
theorem slow_smooth_moment (U M : ℕ) (mp : 0 < M) (up : 0 < U)
    (vl : 20 ≤ log U) :
    (∑ b ∈ window 0 M, ∏ p ∈ primesTo U,
      exp (log p/log U)^b.factorization p)/(M:ℝ) ≤ exp (8*exp 1) := by
  let V := log U
  have vp : 0 < V := by dsimp [V]; linarith
  let w := fun (q j : ℕ) => exp (log q/V)^j
  have pr : ∀ p ∈ primesTo U, p.Prime := fun p hp => (mem_filter.mp hp).2
  have zero : ∀ p ∈ primesTo U, 0 ≤ w p 0 := by intros; simp [w]
  have mono : ∀ p ∈ primesTo U, Monotone (w p) := by
    intro p hp i j ij
    have lp : 0 ≤ log p := log_nonneg (by exact_mod_cast (pr p hp).pos)
    exact pow_le_pow_right₀ (one_le_exp_iff.mpr (div_nonneg lp vp.le)) ij
  have est := layer_product M M (primesTo U) w mp le_rfl pr zero mono
  refine est.trans (le_trans (b := exp (4*exp 1/V * primeLogSum U)) ?_ ?_)
  · unfold primeLogSum
    rw [mul_sum,exp_sum]
    apply prod_le_prod
    · intro p hp
      exact sum_nonneg (fun j _ => div_nonneg
        (layer_pos _ (zero p hp) (mono p hp) j) (by positivity))
    · intro p hp
      have pu := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
      exact slow_smooth_local_mass p M V (pr p hp) vl
        (log_le_log (by exact_mod_cast (pr p hp).pos) (Nat.cast_le.mpr pu))
  · apply exp_le_exp.mpr
    have lu : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    have hi : primeLogSum U ≤ 2*V := by
      dsimp [V]
      linarith [(prime_log_estimate U up).2]
    refine le_trans (mul_le_mul_of_nonneg_left hi (show 0 ≤ 4*exp 1/V by positivity)) ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ vp]
    exact le_of_eq (by ring)

/-- §3, discard rows whose full U-smooth part exceeds sqrt M. -/
theorem slow_large_smooth_count (U M : ℕ) (mp : 0 < M) (up : 0 < U)
    (vl : 20 ≤ log U) :
    let h := fun b : ℕ => ∏ p ∈ primesTo U, p^b.factorization p
    (((window 0 M).filter (fun b => M < (h b)^2)).card:ℝ) ≤
      (M:ℝ)*exp (8*exp 1 - log M/(2*log U)) := by
  intro h
  let D := (window 0 M).filter (fun b => M < (h b)^2)
  let Y := fun b : ℕ => ∏ p ∈ primesTo U, exp (log p/log U)^b.factorization p
  have vp : 0 < log U := by linarith
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  have pt (b : ℕ) (hb : b ∈ D) : exp (log M/(2*log U)) ≤ Y b := by
    have large := (mem_filter.mp hb).2
    have big : (M:ℝ) ≤ (h b:ℝ)^2 := by exact_mod_cast large.le
    have lg := log_le_log mr big
    rw [log_pow] at lg
    have e : (h b:ℝ) = ∏ p ∈ primesTo U, (p:ℝ)^b.factorization p := by
      dsimp [h]
      push_cast <;> rfl
    have id : Y b = exp (log (h b)/log U) := by
      rw [e,log_prod _ _ (fun p hp => pow_ne_zero _
        (by exact_mod_cast (mem_filter.mp hp).2.ne_zero)),div_eq_mul_inv,sum_mul,exp_sum]
      apply prod_congr rfl
      intro p _
      rw [log_pow,mul_assoc,← div_eq_mul_inv,exp_nat_mul]
    rw [id,exp_le_exp]
    norm_num at lg
    rw [div_le_div_iff₀ (by positivity) vp]
    nlinarith
  have sum : (D.card:ℝ)*exp (log M/(2*log U)) ≤ exp (8*exp 1)*(M:ℝ) := by
    calc
      _ = ∑ _b ∈ D, exp (log M/(2*log U)) := by simp
      _ ≤ ∑ b ∈ D, Y b := sum_le_sum pt
      _ ≤ ∑ b ∈ window 0 M, Y b := by
        apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro b _ _
        exact prod_nonneg (fun _ _ => by positivity)
      _ ≤ _ := (div_le_iff₀ mr).mp (slow_smooth_moment U M mp up vl)
  rw [exp_sub, ← mul_div_assoc, mul_comm (M:ℝ)]
  exact (le_div_iff₀ (exp_pos _)).mpr sum

end
end Erdos708
