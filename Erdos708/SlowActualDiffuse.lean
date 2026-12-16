import Erdos708.SlowActualReserve
import Erdos708.ShortSieveCompletion
import Erdos708.WeightedFirstMoment
import Erdos708.DenseGap

namespace Erdos708
open Finset Real Filter
open scoped Classical
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-slow-density-and-fixed-gap.md`,
§2 and §9 (11). Retain the levels p^j ≤ T, where T is the integer
cutoff for M^(1/8). The constant is their reciprocal model mean.
All target estimates below are uniform in the shift, including target
valuations beyond the retained levels.

Candidates pending GitHub CI compilation and foundational review.
-/

def slowDiffuseLight (M : ℕ) (β : ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
  cappedLoad ((primesTo M).filter (fun p => z p ≤ β))
    (fun p j => min (z p*(j:ℝ)) 1)

def slowDiffuseRetained (T : ℕ) (β : ℝ) (z : ℕ → ℝ) : ℕ → ℝ :=
  fun b => ∑ p ∈ (primesTo T).filter (fun p => z p ≤ β),
    min (z p*(min (b.factorization p) (Nat.log p T):ℕ)) 1

def slowDiffuseMean (T : ℕ) (β : ℝ) (z : ℕ → ℝ) : ℝ :=
  ∑ p ∈ (primesTo T).filter (fun p => z p ≤ β),
    ∑ j ∈ range (Nat.log p T),
      (min (z p*((j+1:ℕ):ℝ)) 1-min (z p*(j:ℝ)) 1)/(p:ℝ)^(j+1)

def slowDiffuseError (M T : ℕ) (β : ℝ) : ℝ :=
  Real.sqrt (48*β+(((primesTo T).card:ℝ)^2+32*(primesTo T).card)/M)+
    ((primesTo T).card:ℝ)/T+((primesTo M).card:ℝ)/M+
    2*β*((10+Real.log (M:ℝ)-Real.log (T:ℝ))/Real.log (T:ℝ))

private theorem fg_increment_sum (f : ℕ → ℝ) (K : ℕ) :
    (∑ j ∈ range K, (f (j+1)-f j)) = f K-f 0 := by
  exact Finset.sum_range_sub f K

private theorem fg_telescoping (f : ℕ → ℝ) (n K : ℕ) (bound : n ≤ K) :
    f n-f 0 = ∑ j ∈ range K, if j < n then f (j+1)-f j else 0 := by
  induction K generalizing n with
  | zero => have : n = 0 := by omega
            simp [this]
  | succ K ih =>
    rw [sum_range_succ]
    by_cases h : n ≤ K
    · simp [← ih n h,show ¬K < n by omega]
    · have eq : n = K+1 := by omega
      subst n
      simp only [Nat.lt_succ_self,if_true]
      have step : ∀ j ∈ range K,
          (if j < K+1 then f (j+1)-f j else 0) =
            (if j < K then f (j+1)-f j else 0) := by
        intro j hj
        have := mem_range.mp hj
        simp [this,show j < K+1 by omega]
      rw [sum_congr rfl step,← ih K le_rfl]
      ring

private theorem fg_expand (p b K : ℕ) (pp : p.Prime) (bp : b ≠ 0)
    (f : ℕ → ℝ) (zero : f 0 = 0) :
    f (min (b.factorization p) K) =
      ∑ j ∈ range K, if p^(j+1) ∣ b then f (j+1)-f j else 0 := by
  have h := fg_telescoping f (min (b.factorization p) K) K (min_le_right _ _)
  rw [zero,sub_zero] at h
  rw [h]
  apply sum_congr rfl
  intro j hj
  have jk := mem_range.mp hj
  have eq : j < min (b.factorization p) K ↔ p^(j+1) ∣ b := by
    rw [pp.pow_dvd_iff_le_factorization bp]
    omega
  simp only [eq]

private theorem fg_weight_data (z : ℝ) (zn : 0 ≤ z) :
    (fun j : ℕ => min (z*(j:ℝ)) 1) 0 = 0 ∧
      Monotone (fun j : ℕ => min (z*(j:ℝ)) 1) ∧
      (∀ j : ℕ, 0 ≤ min (z*(j:ℝ)) 1 ∧ min (z*(j:ℝ)) 1 ≤ 1) := by
  refine ⟨by simp,?_,?_⟩
  · intro j k h
    exact min_le_min_right 1 (mul_le_mul_of_nonneg_left (by exact_mod_cast h) zn)
  · intro j
    exact ⟨le_min (mul_nonneg zn (Nat.cast_nonneg _)) zero_le_one,min_le_right _ _⟩

private theorem fg_increment_le (z : ℝ) (zn : 0 ≤ z) (j : ℕ) :
    min (z*((j+1:ℕ):ℝ)) 1-min (z*(j:ℝ)) 1 ≤ z := by
  have h : z*((j+1:ℕ):ℝ) = z*(j:ℝ)+z := by push_cast; ring
  rw [h]
  simp only [min_def]
  split_ifs <;> linarith

private theorem fg_reciprocal_range (p K : ℕ) (pp : p.Prime) :
    (∑ j ∈ range K, (1:ℝ)/(p:ℝ)^(j+1)) ≤ 1/((p:ℝ)-1) := by
  have p0 : (0:ℝ) < p := by exact_mod_cast pp.pos
  have p1 : (1:ℝ) < p := by exact_mod_cast pp.one_lt
  have ident (K : ℕ) :
      (∑ j ∈ range K, (1:ℝ)/(p:ℝ)^(j+1))+
        1/((p:ℝ)^K*((p:ℝ)-1)) = 1/((p:ℝ)-1) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [sum_range_succ]
      have step : (1:ℝ)/(p:ℝ)^(K+1)+
          1/((p:ℝ)^(K+1)*((p:ℝ)-1)) =
            1/((p:ℝ)^K*((p:ℝ)-1)) := by
        rw [pow_succ]
        field_simp [p0.ne',pow_ne_zero K p0.ne',ne_of_gt (sub_pos.mpr p1)]
        <;> ring
      simpa only [Nat.succ_eq_add_one,add_assoc,step] using ih
  have tail : 0 ≤ (1:ℝ)/((p:ℝ)^K*((p:ℝ)-1)) :=
    div_nonneg zero_le_one (mul_nonneg (pow_nonneg p0.le _) (sub_nonneg.mpr p1.le))
  linarith only [ident K,tail]

private theorem fg_model_le (p K : ℕ) (pp : p.Prime) (z : ℝ) (zn : 0 ≤ z) :
    (∑ j ∈ range K,
      (min (z*((j+1:ℕ):ℝ)) 1-min (z*(j:ℝ)) 1)/(p:ℝ)^(j+1)) ≤
        z/((p:ℝ)-1) := by
  refine (sum_le_sum (fun j _ => div_le_div_of_nonneg_right
    (fg_increment_le z zn j) (by positivity))).trans ?_
  calc
    (∑ j ∈ range K, z/(p:ℝ)^(j+1)) =
        z*∑ j ∈ range K, (1:ℝ)/(p:ℝ)^(j+1) := by
          rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    _ ≤ z*(1/((p:ℝ)-1)) := mul_le_mul_of_nonneg_left (fg_reciprocal_range p K pp) zn
    _ = _ := by ring

private theorem fg_reciprocal_twice (p : ℕ) (pp : p.Prime) :
    (1:ℝ)/((p:ℝ)-1) ≤ 2/(p:ℝ) := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
  apply (div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) (by linarith : (0:ℝ) < p)).mpr
  linarith

private theorem fg_layer_mean (s M p K : ℕ) (pp : p.Prime)
    (f : ℕ → ℝ) (zero : f 0 = 0) (mono : Monotone f) (cap : f K ≤ 1) :
    |(∑ b ∈ window s M, f (min (b.factorization p) K))-
      (M:ℝ)*(∑ j ∈ range K, (f (j+1)-f j)/(p:ℝ)^(j+1))| ≤ 1 := by
  let d := fun j => f (j+1)-f j
  have dn (j : ℕ) : 0 ≤ d j := sub_nonneg.mpr (mono (Nat.le_succ j))
  have expand : (∑ b ∈ window s M, f (min (b.factorization p) K)) =
      ∑ j ∈ range K, d j*(countLevel (window s M) (p^(j+1)):ℝ) := by
    calc
      _ = ∑ b ∈ window s M, ∑ j ∈ range K,
          if p^(j+1) ∣ b then d j else 0 := by
        apply sum_congr rfl
        intro b hb
        exact fg_expand p b K pp
          ((Nat.zero_le s).trans_lt (mem_Ioc.mp hb).1).ne' f zero
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        simp only [countLevel,d]
        ring
  have ident : (∑ b ∈ window s M, f (min (b.factorization p) K))-
      (M:ℝ)*(∑ j ∈ range K, (f (j+1)-f j)/(p:ℝ)^(j+1)) =
      ∑ j ∈ range K, d j*((countLevel (window s M) (p^(j+1)):ℝ)-
        (M:ℝ)/(p:ℝ)^(j+1)) := by
    rw [expand,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    dsimp only [d]
    ring
  rw [ident]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := d) ?_).trans ?_)
  · intro j _
    rw [abs_mul,abs_of_nonneg (dn j)]
    have h := selberg_window_floor_error s M (p^(j+1)) (pow_pos pp.pos _)
    rw [Nat.cast_pow] at h
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (dn j)
  · change (∑ j ∈ range K, d j) ≤ 1
    change (∑ j ∈ range K, (f (j+1)-f j)) ≤ 1
    rw [fg_increment_sum,zero,sub_zero]
    exact cap

private theorem fg_layer_pair (s M p q K L : ℕ) (pp : p.Prime) (qp : q.Prime)
    (ne : p ≠ q) (f g : ℕ → ℝ) (fz : f 0 = 0) (gz : g 0 = 0)
    (fm : Monotone f) (gm : Monotone g) (fc : f K ≤ 1) (gc : g L ≤ 1) :
    (∑ b ∈ window s M, f (min (b.factorization p) K)*g (min (b.factorization q) L)) ≤
      (M:ℝ)*(∑ j ∈ range K, (f (j+1)-f j)/(p:ℝ)^(j+1))*
        (∑ k ∈ range L, (g (k+1)-g k)/(q:ℝ)^(k+1))+1 := by
  let d := fun j => f (j+1)-f j
  let e := fun k => g (k+1)-g k
  have dn (j : ℕ) : 0 ≤ d j := sub_nonneg.mpr (fm (Nat.le_succ j))
  have en (k : ℕ) : 0 ≤ e k := sub_nonneg.mpr (gm (Nat.le_succ k))
  have expand :
      (∑ b ∈ window s M, f (min (b.factorization p) K)*g (min (b.factorization q) L)) =
        ∑ j ∈ range K, ∑ k ∈ range L,
          d j*e k*(countLevel (window s M) (p^(j+1)*q^(k+1)):ℝ) := by
    calc
      _ = ∑ b ∈ window s M, ∑ j ∈ range K, ∑ k ∈ range L,
          (if p^(j+1) ∣ b then d j else 0)*(if q^(k+1) ∣ b then e k else 0) := by
        apply sum_congr rfl
        intro b hb
        have bp : b ≠ 0 := ((Nat.zero_le s).trans_lt (mem_Ioc.mp hb).1).ne'
        rw [fg_expand p b K pp bp f fz,
          fg_expand q b L qp bp g gz,sum_mul_sum]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        have cop := ((Nat.coprime_primes pp qp).mpr ne).pow (j+1) (k+1)
        have eq (b : ℕ) :
            (if p^(j+1) ∣ b then d j else 0)*(if q^(k+1) ∣ b then e k else 0) =
              if p^(j+1)*q^(k+1) ∣ b then d j*e k else 0 := by
          have iff : p^(j+1)*q^(k+1) ∣ b ↔ p^(j+1) ∣ b ∧ q^(k+1) ∣ b :=
            ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
              fun h => cop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
          by_cases a : p^(j+1) ∣ b <;> by_cases c : q^(k+1) ∣ b <;> simp [iff,a,c]
        simp_rw [eq]
        rw [← sum_filter,sum_const,nsmul_eq_mul]
        simp only [countLevel]
        ring
  have upper := sum_le_sum fun j (_ : j ∈ range K) =>
    sum_le_sum fun k (_ : k ∈ range L) => (by
      have h := (abs_le.mp (selberg_window_floor_error s M (p^(j+1)*q^(k+1))
        (Nat.mul_pos (pow_pos pp.pos _) (pow_pos qp.pos _)))).2
      have up : (countLevel (window s M) (p^(j+1)*q^(k+1)):ℝ) ≤
          (M:ℝ)/(p^(j+1)*q^(k+1):ℕ)+1 := by linarith only [h]
      exact mul_le_mul_of_nonneg_left up (mul_nonneg (dn j) (en k)))
  have form : (∑ j ∈ range K, ∑ k ∈ range L,
      d j*e k*((M:ℝ)/(p^(j+1)*q^(k+1):ℕ)+1)) =
      (M:ℝ)*(∑ j ∈ range K, d j/(p:ℝ)^(j+1))*
        (∑ k ∈ range L, e k/(q:ℝ)^(k+1))+f K*g L := by
    have ds : ∑ j ∈ range K, d j = f K := by
      change (∑ j ∈ range K, (f (j+1)-f j)) = f K
      rw [fg_increment_sum,fz,sub_zero]
    have es : ∑ k ∈ range L, e k = g L := by
      change (∑ k ∈ range L, (g (k+1)-g k)) = g L
      rw [fg_increment_sum,gz,sub_zero]
    calc
      _ = ∑ j ∈ range K, ∑ k ∈ range L,
          ((M:ℝ)*(d j/(p:ℝ)^(j+1))*(e k/(q:ℝ)^(k+1))+d j*e k) := by
        apply sum_congr rfl
        intro j _
        apply sum_congr rfl
        intro k _
        push_cast
        ring
      _ = (M:ℝ)*(∑ j ∈ range K, d j/(p:ℝ)^(j+1))*
          (∑ k ∈ range L, e k/(q:ℝ)^(k+1))+
            (∑ j ∈ range K, d j)*(∑ k ∈ range L, e k) := by
        simp only [sum_add_distrib,← mul_sum,← sum_mul]
      _ = _ := by rw [ds,es]
  have fn : 0 ≤ f K := by simpa only [fz] using fm (Nat.zero_le K)
  have gn : 0 ≤ g L := by simpa only [gz] using gm (Nat.zero_le L)
  rw [expand]
  rw [form] at upper
  have prod : f K*g L ≤ 1 := by simpa using mul_le_mul fc gc gn zero_le_one
  exact upper.trans (add_le_add_left prod _)

private theorem fg_odd_model (p K : ℕ) (pp : p.Prime) :
    (∑ j ∈ range K, (2*(j:ℝ)+1)/(p:ℝ)^(j+1)) ≤ 6/(p:ℝ) := by
  have p2 : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
  have p0 : (0:ℝ) < p := by linarith
  let x : ℝ := (p:ℝ)⁻¹
  have xp : 0 < x := inv_pos.mpr p0
  have x1 : x < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hn : ‖x‖ < 1 := by simpa [Real.norm_of_nonneg xp.le] using x1
  have series := (((hasSum_coe_mul_geometric_of_norm_lt_one hn).mul_left 2).add
    (hasSum_geometric_of_norm_lt_one hn)).mul_left x
  have bd := sum_le_hasSum (range K)
    (fun i _ => by positivity : ∀ i : ℕ, i ∉ range K →
      0 ≤ x*(2*((i:ℝ)*x^i)+x^i)) series
  have eq : (∑ j ∈ range K, (2*(j:ℝ)+1)/(p:ℝ)^(j+1)) =
      ∑ j ∈ range K, x*(2*((j:ℝ)*x^j)+x^j) := by
    apply sum_congr rfl
    intro j _
    dsimp [x]
    rw [pow_succ,div_eq_mul_inv,mul_inv_rev,inv_pow]
    ring
  rw [eq]
  refine bd.trans ?_
  have dx : 1-x ≠ 0 := by linarith
  calc
    _ = ((p:ℝ)+1)/((p:ℝ)-1)^2 := by
      dsimp [x] at dx ⊢
      field_simp [p0.ne',dx,show (p:ℝ)-1 ≠ 0 by linarith]
      <;> ring
    _ ≤ 6/(p:ℝ) := by
      apply (div_le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < (p:ℝ)-1)) p0).mpr
      nlinarith [sq_nonneg ((p:ℝ)-2)]

private theorem fg_square_increment (z : ℝ) (zn : 0 ≤ z) (j : ℕ) :
    (min (z*((j+1:ℕ):ℝ)) 1)^2-(min (z*(j:ℝ)) 1)^2 ≤
      z^2*(2*(j:ℝ)+1) := by
  have data := fg_weight_data z zn
  by_cases h : z*(j:ℝ) ≤ 1
  · rw [min_eq_left h]
    have bd := pow_le_pow_left₀ (data.2.2 (j+1)).1
      (min_le_left (z*((j+1:ℕ):ℝ)) 1) 2
    push_cast at bd ⊢
    nlinarith only [bd]
  · have h' : 1 ≤ z*((j+1:ℕ):ℝ) := by
      have := mul_nonneg zn (show (0:ℝ) ≤ 1 by norm_num)
      push_cast
      linarith
    rw [min_eq_right (le_of_not_ge h),min_eq_right h',sub_self]
    positivity

private theorem fg_diagonal_model (p K : ℕ) (pp : p.Prime)
    (z β : ℝ) (zn : 0 ≤ z) (zb : z ≤ β) :
    (∑ j ∈ range K,
      ((min (z*((j+1:ℕ):ℝ)) 1)^2-(min (z*(j:ℝ)) 1)^2)/(p:ℝ)^(j+1)) ≤
        6*β*z/(p:ℝ) := by
  refine (sum_le_sum (fun j _ => div_le_div_of_nonneg_right
    (fg_square_increment z zn j) (by positivity))).trans ?_
  have sq : z^2 ≤ β*z := by nlinarith only [mul_le_mul_of_nonneg_right zb zn]
  calc
    (∑ j ∈ range K, z^2*(2*(j:ℝ)+1)/(p:ℝ)^(j+1)) =
        z^2*∑ j ∈ range K, (2*(j:ℝ)+1)/(p:ℝ)^(j+1) := by
          rw [mul_sum]; apply sum_congr rfl; intro j _; ring
    _ ≤ z^2*(6/(p:ℝ)) := mul_le_mul_of_nonneg_left (fg_odd_model p K pp) (sq_nonneg _)
    _ ≤ (β*z)*(6/(p:ℝ)) := mul_le_mul_of_nonneg_right sq (by positivity)
    _ = _ := by ring

/-- §2 applied to the actual capped witness: the first price layers alone
have reciprocal weighted mass at most eight. -/
theorem slow_actual_capped_reciprocal_price (A : Finset ℕ) (s M : ℕ)
    (z : ℕ → ℝ) (mp : 0 < M) (src : A ⊆ window 0 M)
    (half : 2*A.card ≤ M)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (good : 0 ≤ objective A (window s M) (slowActualLoad M z)) :
    (∑ p ∈ primesTo M, z p/(p:ℝ)) ≤ 8 := by
  let w := fun p (j : ℕ) => min (z p*(j:ℝ)) 1
  have data (p : ℕ) (hp : p ∈ primesTo M) := fg_weight_data (z p) (price p hp).1
  have size : (primesTo M).card ≤ M := by
    have sub : primesTo M ⊆ window 0 M := by
      intro p hp
      obtain ⟨h,pp⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨pp.pos,by simpa using (Nat.lt_succ_iff.mp (mem_range.mp h))⟩
    simpa [window] using card_le_card sub
  have budget := (capped_mean_and_entropy M M s A (primesTo M) w mp le_rfl
    (fun p hp => (mem_filter.mp hp).2) size
    (fun p hp => (data p hp).1) (fun p hp => (data p hp).2.1)
    (fun p hp j => (data p hp).2.2 j |>.2) src half good).1
  refine (sum_le_sum ?_).trans budget
  intro p hp
  have layer (j : ℕ) : 0 ≤ priceLayer (w p) j := by
    cases j with
    | zero => simp [priceLayer,w]
    | succ j => exact sub_nonneg.mpr ((data p hp).2.1 (Nat.le_succ j))
  have one := single_le_sum (s := range (M+1))
    (f := fun j => priceLayer (w p) j/(p:ℝ)^j)
    (fun j _ => div_nonneg (layer j) (by positivity))
    (mem_range.mpr (show 1 < M+1 by omega))
  simpa only [priceMass,priceLayer,w,Nat.cast_add,Nat.cast_one,zero_add,mul_one,min_eq_left (price p hp).2,
    Nat.cast_zero,mul_zero,min_eq_left zero_le_one,sub_zero,pow_one] using one

private theorem fg_retained_l1 (s M T : ℕ) (β : ℝ) (z : ℕ → ℝ)
    (mp : 0 < M) (bn : 0 ≤ β)
    (price : ∀ p ∈ primesTo T, 0 ≤ z p ∧ z p ≤ 1)
    (mass : (∑ p ∈ primesTo T, z p/(p:ℝ)) ≤ 8) :
    0 ≤ slowDiffuseMean T β z ∧ slowDiffuseMean T β z ≤ 16 ∧
      (∑ b ∈ window s M, |slowDiffuseRetained T β z b-slowDiffuseMean T β z|) ≤
        (M:ℝ)*Real.sqrt (48*β+
          (((primesTo T).card:ℝ)^2+32*(primesTo T).card)/M) := by
  let P := (primesTo T).filter (fun p => z p ≤ β)
  let K := fun p => Nat.log p T
  let w := fun p (j : ℕ) => min (z p*(j:ℝ)) 1
  let u := fun p => ∑ j ∈ range (K p), (w p (j+1)-w p j)/(p:ℝ)^(j+1)
  let X := fun p (b : ℕ) => w p (min (b.factorization p) (K p))
  let V := slowDiffuseRetained T β z
  let C := slowDiffuseMean T β z
  let N : ℝ := (primesTo T).card
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  have sub : P ⊆ primesTo T := filter_subset _ _
  have pp (p : ℕ) (hp : p ∈ P) := (mem_filter.mp (sub hp)).2
  have wd (p : ℕ) (hp : p ∈ P) := fg_weight_data (z p) (price p (sub hp)).1
  have un (p : ℕ) (hp : p ∈ P) : 0 ≤ u p := by
    exact sum_nonneg fun j _ => div_nonneg
      (sub_nonneg.mpr ((wd p hp).2.1 (Nat.le_succ j))) (by positivity)
  have nP : (P.card:ℝ) ≤ N := by
    dsimp only [N]
    exact_mod_cast card_le_card sub
  have pn : (0:ℝ) ≤ P.card := Nat.cast_nonneg _
  have nn : 0 ≤ N := Nat.cast_nonneg _
  have smallmass : (∑ p ∈ P, z p/(p:ℝ)) ≤ 8 :=
    (sum_le_sum_of_subset_of_nonneg sub
      (fun p hp _ => div_nonneg (price p hp).1 (Nat.cast_nonneg _))).trans mass
  have cn : 0 ≤ C := sum_nonneg un
  have cu : C ≤ 16 := by
    have per (p : ℕ) (hp : p ∈ P) : u p ≤ 2*(z p/(p:ℝ)) := by
      have a := fg_model_le p (K p) (pp p hp) (z p) (price p (sub hp)).1
      have b := mul_le_mul_of_nonneg_left (fg_reciprocal_twice p (pp p hp))
        (price p (sub hp)).1
      change u p ≤ _
      calc
        _ ≤ z p/((p:ℝ)-1) := a
        _ ≤ 2*(z p/(p:ℝ)) := by convert b using 1 <;> ring
    have h := sum_le_sum per
    rw [← mul_sum] at h
    change C ≤ 2*(∑ p ∈ P, z p/(p:ℝ)) at h
    linarith only [h,smallmass]
  have first : |(∑ b ∈ window s M, V b)-(M:ℝ)*C| ≤ P.card := by
    have ident : (∑ b ∈ window s M, V b)-(M:ℝ)*C =
        ∑ p ∈ P, ((∑ b ∈ window s M, X p b)-(M:ℝ)*u p) := by
      change (∑ b ∈ window s M, ∑ p ∈ P, X p b)-
        (M:ℝ)*(∑ p ∈ P, u p) = _
      rw [sum_comm,mul_sum,sum_sub_distrib]
    rw [ident]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h := sum_le_sum fun p hp => fg_layer_mean s M p (K p) (pp p hp) (w p)
      (wd p hp).1 (wd p hp).2.1 ((wd p hp).2.2 (K p)).2
    simpa only [sum_const,nsmul_eq_mul,mul_one] using h
  have second : (∑ b ∈ window s M, (V b)^2) ≤
      (M:ℝ)*C^2+48*β*M+(P.card:ℝ)^2 := by
    have pair (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) :
        (∑ b ∈ window s M, X p b*X q b) ≤
          (M:ℝ)*u p*u q+1+if p = q then 6*β*M*(z p/(p:ℝ)) else 0 := by
      by_cases eq : p = q
      · subst q
        let f := fun j => (w p j)^2
        have fm : Monotone f := by
          intro j k hjk
          exact pow_le_pow_left₀ ((wd p hp).2.2 j).1 ((wd p hp).2.1 hjk) 2
        have fc : f (K p) ≤ 1 := by
          have h := (wd p hp).2.2 (K p)
          simpa only [f,one_pow] using pow_le_pow_left₀ h.1 h.2 2
        have mean := (abs_le.mp (fg_layer_mean s M p (K p) (pp p hp) f
          (by simp [f,w]) fm fc)).2
        have diag := fg_diagonal_model p (K p) (pp p hp) (z p) β
          (price p (sub hp)).1 (mem_filter.mp hp).2
        have d := mul_le_mul_of_nonneg_left diag mr.le
        have paid : (M:ℝ)*(6*β*z p/(p:ℝ)) = 6*β*M*(z p/(p:ℝ)) := by ring
        rw [paid] at d
        rw [if_pos rfl]
        change (∑ b ∈ window s M, X p b*X p b) ≤ _
        have extra : 0 ≤ (M:ℝ)*u p*u p := by
          simpa only [pow_two,mul_assoc] using mul_nonneg mr.le (sq_nonneg (u p))
        have ident : (∑ b ∈ window s M, f (min (b.factorization p) (K p))) =
            ∑ b ∈ window s M, X p b*X p b := by simp only [f,X,pow_two]
        rw [ident] at mean
        dsimp only [f,w] at mean d
        nlinarith only [mean,d,extra]
      · simp only [if_neg eq,add_zero]
        exact fg_layer_pair s M p q (K p) (K q) (pp p hp) (pp q hq) eq
          (w p) (w q) (wd p hp).1 (wd q hq).1
          (wd p hp).2.1 (wd q hq).2.1
          ((wd p hp).2.2 (K p)).2 ((wd q hq).2.2 (K q)).2
    have expand : (∑ b ∈ window s M, (V b)^2) =
        ∑ p ∈ P, ∑ q ∈ P, ∑ b ∈ window s M, X p b*X q b := by
      change (∑ b ∈ window s M, (∑ p ∈ P, X p b)^2) = _
      simp_rw [pow_two,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [expand]
    have h := sum_le_sum fun p hp => sum_le_sum (pair p hp)
    have diag (p : ℕ) (hp : p ∈ P) :
        (∑ q ∈ P, if p = q then 6*β*M*(z p/(p:ℝ)) else 0) =
          6*β*M*(z p/(p:ℝ)) := by simp [hp,eq_comm]
    simp only [sum_add_distrib] at h
    rw [sum_congr rfl diag] at h
    have form : (∑ p ∈ P, ∑ q ∈ P, (M:ℝ)*u p*u q) = (M:ℝ)*C^2 := by
      have mean : (∑ p ∈ P, u p) = C := rfl
      calc
        _ = (∑ p ∈ P, (M:ℝ)*u p)*(∑ q ∈ P, u q) :=
          (sum_mul_sum _ _ _ _).symm
        _ = (M:ℝ)*(∑ p ∈ P, u p)*(∑ q ∈ P, u q) := by
          rw [← mul_sum]
        _ = (M:ℝ)*C^2 := by simp only [mean,pow_two,mul_assoc]
    rw [form] at h
    simp only [sum_const,nsmul_eq_mul,mul_one,← mul_sum] at h
    have allocation := mul_le_mul_of_nonneg_left smallmass
      (show 0 ≤ 6*β*(M:ℝ) by positivity)
    nlinarith only [h,allocation]
  have variance : (∑ b ∈ window s M, (V b-C)^2) ≤
      48*β*M+N^2+32*N := by
    have ident : (∑ b ∈ window s M, (V b-C)^2) =
        (∑ b ∈ window s M, (V b)^2)-2*C*(∑ b ∈ window s M, V b)+(M:ℝ)*C^2 := by
      simp_rw [sub_sq]
      simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul]
      have card : (window s M).card = M := by simp [window]
      rw [card]
      ring
    have low : (M:ℝ)*C-P.card ≤ ∑ b ∈ window s M, V b := by
      have := (abs_le.mp first).1
      linarith only [this]
    have paid := mul_le_mul_of_nonneg_left low (show 0 ≤ 2*C by positivity)
    have count : (P.card:ℝ)^2 ≤ N^2 := pow_le_pow_left₀ pn nP 2
    have linear : 2*C*(P.card:ℝ) ≤ 32*N := by
      have a := mul_le_mul_of_nonneg_right cu pn
      have b := mul_le_mul_of_nonneg_left nP (by norm_num : (0:ℝ) ≤ 32)
      linarith only [a,b]
    rw [ident]
    linarith only [second,paid,count,linear]
  refine ⟨cn,cu,?_⟩
  let B := 48*β+(N^2+32*N)/(M:ℝ)
  have bp : 0 ≤ B := by dsimp [B]; positivity
  have cs := sum_mul_sq_le_sq_mul_sq (window s M) (fun b => |V b-C|) (fun _ => (1:ℝ))
  simp only [mul_one,sq_abs,one_pow,sum_const,nsmul_eq_mul,mul_one] at cs
  have card : (window s M).card = M := by simp [window]
  rw [card] at cs
  have vb := mul_le_mul_of_nonneg_right variance mr.le
  have ident : (48*β*(M:ℝ)+N^2+32*N)*(M:ℝ) = ((M:ℝ)*Real.sqrt B)^2 := by
    rw [mul_pow,Real.sq_sqrt bp]
    dsimp only [B]
    field_simp [mr.ne']
    <;> ring
  rw [ident] at vb
  have lhs : 0 ≤ ∑ b ∈ window s M, |V b-C| := sum_nonneg fun _ _ => abs_nonneg _
  have rhs : 0 ≤ (M:ℝ)*Real.sqrt B := mul_nonneg mr.le (Real.sqrt_nonneg _)
  change (∑ b ∈ window s M, |V b-C|) ≤ (M:ℝ)*Real.sqrt B
  nlinarith only [cs,vb,lhs,rhs]

private theorem fg_discarded_mean (s M T : ℕ) (β : ℝ) (z : ℕ → ℝ)
    (tp : 0 < T) (tm : T ≤ M) (bn : 0 ≤ β)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) (two : 2 ≤ T) :
    0 ≤ (∑ b ∈ window s M, (slowDiffuseLight M β z b-slowDiffuseRetained T β z b)) ∧
      (∑ b ∈ window s M, (slowDiffuseLight M β z b-slowDiffuseRetained T β z b)) ≤
        (M:ℝ)*(((primesTo T).card:ℝ)/T+((primesTo M).card:ℝ)/M+
          2*β*((10+Real.log (M:ℝ)-Real.log (T:ℝ))/Real.log (T:ℝ))) := by
  let P := (primesTo M).filter (fun p => z p ≤ β)
  let S := (primesTo T).filter (fun p => z p ≤ β)
  let w := fun p (j : ℕ) => min (z p*(j:ℝ)) 1
  have mp : 0 < M := tp.trans_le tm
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  have tr : (0:ℝ) < T := by exact_mod_cast tp
  have inc : primesTo T ⊆ primesTo M := by
    intro p hp
    obtain ⟨h,pp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp h; omega),pp⟩
  have sub : S ⊆ P := filter_subset_filter _ inc
  have pp (p : ℕ) (hp : p ∈ P) := (mem_filter.mp (mem_filter.mp hp).1).2
  have wd (p : ℕ) (hp : p ∈ P) := fg_weight_data (z p) (price p (mem_filter.mp hp).1).1
  have point (b : ℕ) : slowDiffuseLight M β z b-slowDiffuseRetained T β z b =
      (∑ p ∈ S, (w p (b.factorization p)-w p (min (b.factorization p) (Nat.log p T))))+
        ∑ p ∈ P\S, w p (b.factorization p) := by
    have split := sum_sdiff (f := fun p => w p (b.factorization p)) sub
    change (∑ p ∈ P, w p (b.factorization p))-
      (∑ p ∈ S, w p (min (b.factorization p) (Nat.log p T))) = _
    rw [sum_sub_distrib]
    linarith only [split]
  have pos (b : ℕ) : 0 ≤ slowDiffuseLight M β z b-slowDiffuseRetained T β z b := by
    rw [point]
    exact add_nonneg (sum_nonneg fun p hp => sub_nonneg.mpr
      ((wd p (sub hp)).2.1 (min_le_left _ _)))
      (sum_nonneg fun p hp => ((wd p (mem_sdiff.mp hp).1).2.2 _).1)
  have small (p : ℕ) (hp : p ∈ S) :
      (∑ b ∈ window s M, (w p (b.factorization p)-w p (min (b.factorization p) (Nat.log p T)))) ≤
        (M:ℝ)/T+1 := by
    let K := Nat.log p T
    have pr := pp p (sub hp)
    have each (b : ℕ) (hb : b ∈ window s M) :
        w p (b.factorization p)-w p (min (b.factorization p) K) ≤
          if p^(K+1) ∣ b then (1:ℝ) else 0 := by
      by_cases dv : p^(K+1) ∣ b
      · rw [if_pos dv]
        linarith only [((wd p (sub hp)).2.2 (b.factorization p)).2,
          ((wd p (sub hp)).2.2 (min (b.factorization p) K)).1]
      · have low : b.factorization p ≤ K := by
          have bp : b ≠ 0 := ((Nat.zero_le s).trans_lt (mem_Ioc.mp hb).1).ne'
          apply le_of_not_gt
          intro high
          exact dv ((pr.pow_dvd_iff_le_factorization bp).mpr (by omega))
        rw [if_neg dv,min_eq_left low,sub_self]
    have count := sum_le_sum each
    have ident : (∑ b ∈ window s M, if p^(K+1) ∣ b then (1:ℝ) else 0) =
        (countLevel (window s M) (p^(K+1)):ℝ) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
    rw [ident] at count
    have floor := (abs_le.mp (selberg_window_floor_error s M (p^(K+1)) (pow_pos pr.pos _))).2
    have big : (T:ℝ) ≤ (p^(K+1):ℕ) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self pr.one_lt T).le
    have recip := div_le_div_of_nonneg_left mr.le tr big
    change (∑ b ∈ window s M,
      (w p (b.factorization p)-w p (min (b.factorization p) K))) ≤ _
    linarith only [count,floor,recip]
  have large (p : ℕ) (hp : p ∈ P\S) :
      (∑ b ∈ window s M, w p (b.factorization p)) ≤
        (M:ℝ)*(2*β/(p:ℝ))+1 := by
    have mem := (mem_sdiff.mp hp).1
    let K := (window s M).sup (fun b => b.factorization p)
    have cut (b : ℕ) (hb : b ∈ window s M) : b.factorization p ≤ K :=
      le_sup (f := fun b => b.factorization p) hb
    have first := (abs_le.mp (fg_layer_mean s M p K (pp p mem) (w p)
      (wd p mem).1 (wd p mem).2.1 ((wd p mem).2.2 K).2)).2
    have model := fg_model_le p K (pp p mem) (z p) (price p (mem_filter.mp mem).1).1
    have recip := mul_le_mul_of_nonneg_left (fg_reciprocal_twice p (pp p mem))
      (price p (mem_filter.mp mem).1).1
    have zb := mul_le_mul_of_nonneg_right (mem_filter.mp mem).2
      (show 0 ≤ 2/(p:ℝ) by positivity)
    have u : (∑ j ∈ range K, (w p (j+1)-w p j)/(p:ℝ)^(j+1)) ≤ 2*β/(p:ℝ) := by
      change (∑ j ∈ range K, _) ≤ _
      calc
        _ ≤ z p/((p:ℝ)-1) := model
        _ ≤ z p*(2/(p:ℝ)) := by convert recip using 1 <;> ring
        _ ≤ β*(2/(p:ℝ)) := zb
        _ = _ := by ring
    have bound := mul_le_mul_of_nonneg_left u mr.le
    have eq : (∑ b ∈ window s M, w p (min (b.factorization p) K)) =
        ∑ b ∈ window s M, w p (b.factorization p) := by
      exact sum_congr rfl fun b hb => congrArg (w p) (min_eq_left (cut b hb))
    rw [eq] at first
    linarith only [first,bound]
  have band := slow_prime_interval_reciprocal (P\S) T M two tm (by
    intro p hp
    have mem := (mem_sdiff.mp hp).1
    have pr := pp p mem
    have upper : p ≤ M := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp (mem_filter.mp mem).1).1)
    have lower : T < p := by
      apply lt_of_not_ge
      intro low
      have pT : p ∈ primesTo T :=
        mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le low),pr⟩
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨pT,(mem_filter.mp mem).2⟩)
    exact ⟨pr,lower,upper⟩)
  have counts : (S.card:ℝ)+(P\S).card ≤ (primesTo M).card := by
    have disj : (P\S).card+S.card = P.card := card_sdiff_add_card_eq_card sub
    have h := card_le_card (show P ⊆ primesTo M from filter_subset _ _)
    exact_mod_cast (by omega : S.card+(P\S).card ≤ (primesTo M).card)
  have sc : (S.card:ℝ) ≤ (primesTo T).card := by
    exact_mod_cast card_le_card (show S ⊆ primesTo T from filter_subset _ _)
  have total := add_le_add (sum_le_sum small) (sum_le_sum large)
  have ident : (∑ b ∈ window s M, (slowDiffuseLight M β z b-slowDiffuseRetained T β z b)) =
      (∑ p ∈ S, ∑ b ∈ window s M,
        (w p (b.factorization p)-w p (min (b.factorization p) (Nat.log p T))))+
      ∑ p ∈ P\S, ∑ b ∈ window s M, w p (b.factorization p) := by
    simp_rw [point]
    rw [sum_add_distrib,sum_comm, sum_comm (s := window s M)]
  have sums :
      (∑ p ∈ S, ((M:ℝ)/T+1))+
      (∑ p ∈ P\S, ((M:ℝ)*(2*β/(p:ℝ))+1)) =
        (M:ℝ)/T*S.card+S.card+(M:ℝ)*(2*β*(∑ p ∈ P\S, (1:ℝ)/p))+(P\S).card := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul]
    simp only [div_eq_mul_inv,← mul_sum]
    ring
  rw [sums] at total
  have a := mul_le_mul_of_nonneg_left sc (div_nonneg mr.le tr.le)
  have b := mul_le_mul_of_nonneg_left band (show 0 ≤ (M:ℝ)*(2*β) by positivity)
  refine ⟨sum_nonneg fun b _ => pos b,?_⟩
  rw [ident]
  have allocation : (M:ℝ)*(((primesTo T).card:ℝ)/T+((primesTo M).card:ℝ)/M+
      2*β*((10+Real.log (M:ℝ)-Real.log (T:ℝ))/Real.log (T:ℝ))) =
      (M:ℝ)/T*(primesTo T).card+(primesTo M).card+
        (M:ℝ)*(2*β)*((10+Real.log (M:ℝ)-Real.log (T:ℝ))/Real.log (T:ℝ)) := by
    field_simp [mr.ne']
    <;> ring
  rw [allocation]
  linarith only [total,a,b,counts]

/-- §9 (11), finite arithmetic estimate. No mean, covariance or discarded
price approximation is assumed: each term is obtained from shifted multiple
counts, the light-price diagonal bound and the actual capped mean budget. -/
theorem slow_actual_diffuse_light_finite (A : Finset ℕ) (s M T : ℕ)
    (β : ℝ) (z : ℕ → ℝ) (two : 2 ≤ T) (tm : T ≤ M) (bn : 0 ≤ β)
    (src : A ⊆ window 0 M) (half : 2*A.card ≤ M)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1)
    (good : 0 ≤ objective A (window s M) (slowActualLoad M z)) :
    0 ≤ slowDiffuseMean T β z ∧
      (∑ b ∈ window 0 M, |slowDiffuseLight M β z b-slowDiffuseMean T β z|)+
        (∑ b ∈ window s M, |slowDiffuseLight M β z b-slowDiffuseMean T β z|) ≤
          2*(M:ℝ)*slowDiffuseError M T β := by
  have tp : 0 < T := by omega
  have mp : 0 < M := tp.trans_le tm
  have inc : primesTo T ⊆ primesTo M := by
    intro p hp
    obtain ⟨h,pp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp h; omega),pp⟩
  have mass := slow_actual_capped_reciprocal_price A s M z mp src half price good
  have smallmass : (∑ p ∈ primesTo T, z p/(p:ℝ)) ≤ 8 :=
    (sum_le_sum_of_subset_of_nonneg inc
      (fun p hp _ => div_nonneg (price p hp).1 (Nat.cast_nonneg _))).trans mass
  have retained (v : ℕ) := fg_retained_l1 v M T β z mp bn (fun p hp => price p (inc hp)) smallmass
  have discarded (v : ℕ) := fg_discarded_mean v M T β z tp tm bn price two
  have point (b : ℕ) : 0 ≤ slowDiffuseLight M β z b-slowDiffuseRetained T β z b := by
    let P := (primesTo M).filter (fun p => z p ≤ β)
    let S := (primesTo T).filter (fun p => z p ≤ β)
    have sub : S ⊆ P := filter_subset_filter _ inc
    have h : slowDiffuseRetained T β z b ≤ slowDiffuseLight M β z b := by
      refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg sub ?_)
      · intro p hp
        exact (fg_weight_data (z p) (price p (inc (mem_filter.mp hp).1)).1).2.1
          (min_le_left (b.factorization p) (Nat.log p T))
      · intro p hp _
        exact (fg_weight_data (z p) (price p (mem_filter.mp hp).1).1).2.2 _ |>.1
    exact sub_nonneg.mpr h
  have one (v : ℕ) :
      (∑ b ∈ window v M, |slowDiffuseLight M β z b-slowDiffuseMean T β z|) ≤
        (M:ℝ)*slowDiffuseError M T β := by
    have each (b : ℕ) (_ : b ∈ window v M) :
        |slowDiffuseLight M β z b-slowDiffuseMean T β z| ≤
          |slowDiffuseRetained T β z b-slowDiffuseMean T β z|+
            (slowDiffuseLight M β z b-slowDiffuseRetained T β z b) := by
      have h := abs_add (slowDiffuseRetained T β z b-slowDiffuseMean T β z)
        (slowDiffuseLight M β z b-slowDiffuseRetained T β z b)
      rw [abs_of_nonneg (point b)] at h
      convert h using 1 <;> congr 1 <;> ring
    have h := add_le_add (retained v).2.2 (discarded v).2
    rw [← sum_add_distrib] at h
    exact ((sum_le_sum each).trans h).trans_eq (by unfold slowDiffuseError; ring)
  exact ⟨(retained 0).1,by nlinarith only [one 0,one s]⟩

private theorem fg_cutoff_tendsto :
    Tendsto (fun M : ℕ => M.sqrt.sqrt.sqrt) atTop atTop := by
  apply tendsto_atTop.2
  intro N
  filter_upwards [eventually_ge_atTop (N^8)] with M h
  apply Nat.le_sqrt'.mpr
  apply Nat.le_sqrt'.mpr
  apply Nat.le_sqrt'.mpr
  simpa only [← pow_mul] using h

private theorem fg_cutoff_powers (M : ℕ) :
    (M.sqrt.sqrt.sqrt)^8 ≤ M ∧ M < (M.sqrt.sqrt.sqrt+1)^8 := by
  let T := M.sqrt.sqrt.sqrt
  have a := Nat.sqrt_le' M
  have b := Nat.sqrt_le' M.sqrt
  have c := Nat.sqrt_le' M.sqrt.sqrt
  have lower : T^8 ≤ M := calc
    T^8 = (T^2)^4 := by ring
    _ ≤ (M.sqrt.sqrt)^4 := pow_le_pow_left₀ (Nat.zero_le _) c 4
    _ = ((M.sqrt.sqrt)^2)^2 := by ring
    _ ≤ (M.sqrt)^2 := pow_le_pow_left₀ (Nat.zero_le _) b 2
    _ ≤ M := a
  have a' : M < (M.sqrt+1)^2 := Nat.lt_succ_sqrt' M
  have b' : M.sqrt+1 ≤ (M.sqrt.sqrt+1)^2 := Nat.lt_succ_sqrt' M.sqrt
  have c' : M.sqrt.sqrt+1 ≤ (T+1)^2 := Nat.lt_succ_sqrt' M.sqrt.sqrt
  have upper : M < (T+1)^8 := calc
    M < (M.sqrt+1)^2 := a'
    _ ≤ ((M.sqrt.sqrt+1)^2)^2 := pow_le_pow_left₀ (Nat.zero_le _) b' 2
    _ = (M.sqrt.sqrt+1)^4 := by ring
    _ ≤ ((T+1)^2)^4 := pow_le_pow_left₀ (Nat.zero_le _) c' 4
    _ = (T+1)^8 := by ring
  exact ⟨lower,upper⟩

private theorem fg_error_eventually (β η : ℝ) (bp : 0 < β) (bu : β ≤ 1) (ep : 0 < η) :
    ∀ᶠ M : ℕ in atTop,
      2*slowDiffuseError M M.sqrt.sqrt.sqrt β ≤ 128*Real.sqrt β+η := by
  let T := fun M : ℕ => M.sqrt.sqrt.sqrt
  have ht := fg_cutoff_tendsto
  have tr : Tendsto (fun M => (T M:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  have logt := Real.tendsto_log_atTop.comp tr
  have small := (tr.const_div_atTop 33).sqrt
  simp only [Real.sqrt_zero] at small
  have np := ht.eventually (prime_count_sublinear (η/8) (by positivity))
  filter_upwards [ht.eventually (eventually_ge_atTop 2),
    logt.eventually (eventually_ge_atTop 1),
    small.eventually_lt_const (show 0 < η/8 by positivity),np,
    prime_count_sublinear (η/8) (by positivity)] with M two logone tail primesT primesM
  change 2 ≤ T M at two
  change 1 ≤ Real.log (T M:ℝ) at logone
  change ((primesTo (T M)).card:ℝ)/(T M) ≤ η/8 at primesT
  have tp : 0 < T M := by omega
  have trp : (0:ℝ) < T M := by exact_mod_cast tp
  have t1 : (1:ℝ) ≤ T M := by exact_mod_cast (show 1 ≤ T M by omega)
  have tm : T M ≤ M := (Nat.sqrt_le_self _).trans
    ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))
  have mp : 0 < M := tp.trans_le tm
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  have powers := fg_cutoff_powers M
  have eight : (T M:ℝ)^8 ≤ M := by exact_mod_cast powers.1
  have three : (T M:ℝ)^3 ≤ M :=
    (pow_le_pow_right₀ t1 (by decide : 3 ≤ 8)).trans eight
  have powerupper : (M:ℝ) ≤ (T M:ℝ)^16 := by
    have a : (M:ℝ) ≤ ((T M:ℝ)+1)^8 := by exact_mod_cast powers.2.le
    have b : (T M:ℝ)+1 ≤ (T M:ℝ)^2 := by
      have t2 : (2:ℝ) ≤ T M := by exact_mod_cast two
      have product := mul_nonneg (sub_nonneg.mpr t2)
        (show 0 ≤ (T M:ℝ)+1 by positivity)
      nlinarith only [product]
    exact a.trans ((pow_le_pow_left₀ (by positivity) b 8).trans_eq (by ring))
  have logupper := Real.log_le_log mr powerupper
  rw [Real.log_pow] at logupper
  norm_num at logupper
  have band : (10+Real.log (M:ℝ)-Real.log (T M:ℝ))/Real.log (T M:ℝ) ≤ 25 := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log (T M:ℝ))).mpr
    linarith only [logupper,logone]
  have card : ((primesTo (T M)).card:ℝ) ≤ T M := by
    have sub : primesTo (T M) ⊆ window 0 (T M) := by
      intro p hp
      obtain ⟨h,pp⟩ := mem_filter.mp hp
      exact mem_Ioc.mpr ⟨pp.pos,by simpa using Nat.lt_succ_iff.mp (mem_range.mp h)⟩
    exact_mod_cast (by simpa [window] using card_le_card sub : (primesTo (T M)).card ≤ T M)
  have nn : (0:ℝ) ≤ (primesTo (T M)).card := Nat.cast_nonneg _
  have numerator : ((primesTo (T M)).card:ℝ)^2+32*(primesTo (T M)).card ≤
      33*(T M:ℝ)^2 := by
    have sq := pow_le_pow_left₀ nn card 2
    have linear : (T M:ℝ) ≤ (T M:ℝ)^2 := by
      simpa only [pow_one] using pow_le_pow_right₀ t1 (by decide : 1 ≤ 2)
    linarith only [sq,card,linear]
  have quotient : (((primesTo (T M)).card:ℝ)^2+32*(primesTo (T M)).card)/(M:ℝ) ≤
      33/(T M:ℝ) := by
    apply (div_le_div_iff₀ mr trp).mpr
    have a := mul_le_mul_of_nonneg_right numerator trp.le
    nlinarith only [a,three]
  have square : Real.sqrt (48*β+
      (((primesTo (T M)).card:ℝ)^2+32*(primesTo (T M)).card)/M) ≤
        7*Real.sqrt β+Real.sqrt (33/(T M:ℝ)) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have sqb := Real.sq_sqrt bp.le
    have sqt := Real.sq_sqrt (show 0 ≤ 33/(T M:ℝ) by positivity)
    have cross : 0 ≤ Real.sqrt β*Real.sqrt (33/(T M:ℝ)) := by positivity
    nlinarith only [sqb,sqt,cross,quotient,bp.le]
  have beta : β ≤ Real.sqrt β := by
    apply Real.le_sqrt_of_sq_le
    have h := mul_le_mul_of_nonneg_left bu bp.le
    nlinarith only [h]
  have bp' : 0 ≤ 2*β := by positivity
  have bandpaid := mul_le_mul_of_nonneg_left band bp'
  change 2*(Real.sqrt (48*β+
      (((primesTo (T M)).card:ℝ)^2+32*(primesTo (T M)).card)/M)+
      ((primesTo (T M)).card:ℝ)/(T M)+((primesTo M).card:ℝ)/M+
      2*β*((10+Real.log (M:ℝ)-Real.log (T M:ℝ))/Real.log (T M:ℝ))) ≤ _
  linarith only [square,tail,primesT,primesM,bandpaid,beta,Real.sqrt_nonneg β,ep]

/-- §9 (11): one actual reciprocal-model constant approximates the light
load on both the canonical and every shifted interval. The cutoff is the
integer eighth root, and the error is uniform in all original witnesses. -/
theorem slow_eventual_actual_diffuse_light (β η : ℝ)
    (bp : 0 < β) (bu : β ≤ 1) (ep : 0 < η) :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → 2*A.card ≤ M →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      0 ≤ objective A (window s M) (slowActualLoad M z) →
      let C := slowDiffuseMean M.sqrt.sqrt.sqrt β z
      0 ≤ C ∧
        (∑ b ∈ window 0 M, |slowDiffuseLight M β z b-C|)+
          (∑ b ∈ window s M, |slowDiffuseLight M β z b-C|) ≤
            (128*Real.sqrt β+η)*(M:ℝ) := by
  filter_upwards [fg_error_eventually β η bp bu ep,
    fg_cutoff_tendsto.eventually (eventually_ge_atTop 2)] with M error two
  intro s A z src half price good C
  have tm : M.sqrt.sqrt.sqrt ≤ M := (Nat.sqrt_le_self _).trans
    ((Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _))
  have actual := slow_actual_diffuse_light_finite A s M M.sqrt.sqrt.sqrt β z
    two tm bp.le src half price good
  refine ⟨actual.1,actual.2.trans ?_⟩
  have h := mul_le_mul_of_nonneg_right error (Nat.cast_nonneg (α := ℝ) M)
  nlinarith only [h]

end
end Erdos708
