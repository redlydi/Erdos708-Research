import Erdos708.WindowSieve

namespace Erdos708
open Finset Real

private theorem sieve_ratio (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime)
    (t : ℝ) (ht : 0 ≤ t) :
    sieveProd P t ≤ exp ((t+2)*reciprocalMass P) * sieveProd P (-1) := by
  unfold sieveProd reciprocalMass
  rw [mul_sum,exp_sum,← prod_mul_distrib]
  refine prod_le_prod (fun p _ => by positivity) fun p h => ?_
  have hp : (2:ℝ) ≤ p := by exact_mod_cast (pr p h).two_le
  have pp : (0:ℝ) < p := by linarith
  have inv : (1:ℝ)/p ≤ 1/2 := by gcongr
  have base : 1 ≤ exp (2/p) * (1 + (-1:ℝ)/p) := by
    rw [neg_div,← sub_eq_add_neg]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp (2/p)) (by linarith))
    rw [show (2:ℝ)/p = 2*(1/p) by ring]
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 1/p by positivity) (sub_nonneg.mpr inv)]
  rw [show (t+2)*(1/(p:ℝ)) = t/p+2/p by ring,exp_add,mul_assoc]
  exact (show 1+t/p ≤ exp (t/p) by simpa [add_comm] using add_one_le_exp (t/p)).trans
    (le_mul_of_one_le_right (exp_pos _).le base)

private theorem inv_density (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) :
    1 ≤ exp (2*reciprocalMass P)*sieveProd P (-1) := by
  simpa [sieveProd] using sieve_ratio P pr 0 le_rfl

private theorem trunc (P : Finset ℕ) (pr : ∀ p ∈ P, p.Prime) (k : ℕ) (D : ℝ)
    (mass : reciprocalMass P ≤ 3*D) (depth : 100*D ≤ k) :
    sieveProd P 2 / 2^k ≤ exp (-38*D)*sieveProd P (-1) := by
  have v : 0 < sieveProd P (-1) := pos_of_mul_pos_right
    (zero_lt_one.trans_le (inv_density P pr)) (exp_pos _).le
  have low := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [log_div one_ne_zero (by norm_num),log_one] at low
  rw [div_le_iff₀ (by positivity)]
  refine (sieve_ratio P pr 2 (by norm_num)).trans ?_
  rw [mul_right_comm,← exp_log (by positivity : (0:ℝ)<2^k),← exp_add,log_pow]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by linarith)
      (Nat.cast_nonneg (α := ℝ) k)])) v.le

/-- Relative form of the two-block window estimate. Take D = log log M
and T = log D. The rounding budget is checked independently of the shift. -/
theorem relative_window_sieve (s M d j k : ℕ) (Q P : Finset ℕ) (D T : ℝ)
    (dp : 0 < d) (pq : ∀ q ∈ Q, q.Prime) (pp : ∀ p ∈ P, p.Prime)
    (dis : Disjoint P Q) (dq : ∀ q ∈ Q, Nat.Coprime d q) (cd : ∀ p ∈ P, Nat.Coprime d p)
    (tp : 0 ≤ T) (td : T ≤ D) (mq : reciprocalMass Q ≤ 3*D) (mp : reciprocalMass P ≤ 3*T)
    (dj : 100*D ≤ j) (tk : 100*T ≤ k)
    (budget : ((Q.card:ℝ)+1)^j*((P.card:ℝ)+1)^k ≤ (M:ℝ)/d * exp (-40*D)) :
    |(countLevel (siftRows (siftRows (window s M) Q) P) d : ℝ) -
      M*sieveProd Q (-1)*sieveProd P (-1)/d| ≤
      3*exp (-26*T)*(M*sieveProd Q (-1)*sieveProd P (-1)/d) := by
  have q := inv_density Q pq
  have p := inv_density P pp
  have vq := pos_of_mul_pos_right (zero_lt_one.trans_le q) (exp_pos _).le
  have vp := pos_of_mul_pos_right (zero_lt_one.trans_le p) (exp_pos _).le
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  let V := sieveProd Q (-1) * sieveProd P (-1)
  have a : exp (-40*D) ≤ exp (-26*T)*V := by
    refine (le_mul_of_one_le_right (exp_pos (-40*D)).le
      (one_le_mul_of_one_le_of_one_le q p)).trans ?_
    rw [mul_mul_mul_comm (exp _) (sieveProd Q _),← exp_add,← mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (mul_pos vq vp).le
  have b : (sieveProd Q 2 / 2^j)*sieveProd P 1 ≤ exp (-26*T)*V := by
    have np : 0 ≤ sieveProd P 1 := prod_nonneg fun i _ => by positivity
    refine (mul_le_mul (trunc Q pq j D mq dj) (sieve_ratio P pp 1 zero_le_one)
      np (by positivity)).trans ?_
    rw [mul_mul_mul_comm,← exp_add]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (mul_pos vq vp).le
  have c : sieveProd Q (-1)*(sieveProd P 2 / 2^k) ≤ exp (-26*T)*V := by
    refine (mul_le_mul_of_nonneg_left (trunc P pp k T mp tk) vq.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) (mul_pos vq vp).le
  refine (two_block_sieve s M d j k Q P 2 2 (by norm_num) (by norm_num) dp pq pp dis dq cd).trans ?_
  have z : 0 ≤ (M:ℝ)/d := by positivity
  have h := add_le_add (budget.trans (mul_le_mul_of_nonneg_left a z))
    (mul_le_mul_of_nonneg_left (add_le_add b c) z)
  unfold V at h
  convert h using 1 <;> ring


/-- §3 (3), relative truncation with the incoming proportional error preserved. -/
theorem slow_relative_sieve_pass (S Q P : Finset ℕ) (d k : ℕ)
    (H E δ t : ℝ) (hp : 0≤H) (ep : 0≤E) (dn : 0≤δ) (tp : 0<t)
    (base : ∀ r : ℕ, 0<r → (∀ q∈Q, Nat.Coprime r q) →
      |(countLevel S r:ℝ)-H/r|≤E+H*δ/r)
    (pr : ∀ p∈P,p.Prime) (sep : ∀ p∈P,∀ q∈Q,Nat.Coprime p q)
    (dp : 0<d) (dq : ∀ q∈Q,Nat.Coprime d q) (cd : ∀ p∈P,Nat.Coprime d p) :
    |(countLevel (siftRows S P) d:ℝ)-H*sieveProd P (-1)/d|≤
      E*((P.card:ℝ)+1)^k +
        H*sieveProd P (-1)*(δ*exp (3*reciprocalMass P)+
          exp ((t+2)*reciprocalMass P)/t^k)/d := by
  have h := sieve_pass S Q P d k H E (H*δ) t hp ep (mul_nonneg hp dn) tp
    base pr sep dp dq cd
  have r1 := sieve_ratio P pr 1 zero_le_one
  norm_num at r1
  have r2 := sieve_ratio P pr t tp.le
  have a := mul_le_mul_of_nonneg_left r1 (mul_nonneg hp dn)
  have b := mul_le_mul_of_nonneg_left r2 (div_nonneg hp (pow_nonneg tp.le k))
  have dr : (0:ℝ)≤d := Nat.cast_nonneg _
  calc
    _ ≤ _ := h
    _ ≤ E*((P.card:ℝ)+1)^k +
        (H*δ*(exp (3*reciprocalMass P)*sieveProd P (-1))+
          H/t^k*(exp ((t+2)*reciprocalMass P)*sieveProd P (-1)))/d :=
      add_le_add_left (div_le_div_of_nonneg_right (add_le_add a b) dr) _
    _ = _ := by ring

/-- §3 (3), iteration of the existing finite sieve over disjoint prime bands. -/
theorem slow_relative_sieve_iteration
    (S Q P : ℕ → Finset ℕ) (k : ℕ → ℕ) (H E δ t : ℕ → ℝ)
    (hp : ∀ i,0≤H i) (ep : ∀ i,0≤E i) (dn : ∀ i,0≤δ i) (tp : ∀ i,0<t i)
    (pr : ∀ i,∀ p∈P i,p.Prime)
    (sep : ∀ i,∀ p∈P i,∀ q∈Q i,Nat.Coprime p q)
    (ss : ∀ i,S (i+1)=siftRows (S i) (P i))
    (qs : ∀ i,Q (i+1)=Q i ∪ P i)
    (hs : ∀ i,H (i+1)=H i*sieveProd (P i) (-1))
    (es : ∀ i,E (i+1)=E i*(((P i).card:ℝ)+1)^k i)
    (ds : ∀ i,δ (i+1)=δ i*exp (3*reciprocalMass (P i))+
      exp ((t i+2)*reciprocalMass (P i))/(t i)^k i)
    (base : ∀ d : ℕ,0<d → (∀ q∈Q 0,Nat.Coprime d q) →
      |(countLevel (S 0) d:ℝ)-H 0/d|≤E 0+H 0*δ 0/d) :
    ∀ i d : ℕ,0<d → (∀ q∈Q i,Nat.Coprime d q) →
      |(countLevel (S i) d:ℝ)-H i/d|≤E i+H i*δ i/d := by
  intro i
  induction i with
  | zero => exact base
  | succ i ih =>
    intro d dp free
    have qfree : ∀ q∈Q i,Nat.Coprime d q := by
      intro q h
      apply free q
      rw [qs i]
      exact mem_union_left _ h
    have pfree : ∀ p∈P i,Nat.Coprime d p := by
      intro p h
      apply free p
      rw [qs i]
      exact mem_union_right _ h
    have step := slow_relative_sieve_pass (S i) (Q i) (P i) d (k i)
      (H i) (E i) (δ i) (t i) (hp i) (ep i) (dn i) (tp i) ih
      (pr i) (sep i) dp qfree pfree
    rw [ss i,hs i,es i,ds i]
    exact step

/-- §3 (3), per-band depth budget for the B^-90 relative error at slow deficit scale. -/
theorem slow_sieve_relative_contraction (ell r μ δ : ℝ) (k : ℕ)
    (el : 0≤ell) (rp : 0≤r) (mass : μ≤10)
    (incoming : δ≤exp (-90*ell-32*(r+1)))
    (depth : 64*ell+24*r+100≤k) :
    δ*exp (3*μ)+exp (10*μ)/(8:ℝ)^k≤exp (-90*ell-32*r) := by
  have low := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
  rw [log_div one_ne_zero (by norm_num),log_one] at low
  have log8 : (3/2:ℝ)≤log 8 := by
    rw [show (8:ℝ)=2^3 by norm_num,log_pow]
    norm_num <;> linarith
  have a : δ*exp (3*μ)≤exp (-90*ell-32*r-2) := by
    calc
      _ ≤ exp (-90*ell-32*(r+1))*exp 30 :=
        mul_le_mul incoming (exp_le_exp.mpr (by linarith)) (exp_pos _).le (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1 <;> ring
  have poweq : (8:ℝ)^k=exp ((k:ℝ)*log 8) := by
    rw [exp_nat_mul,exp_log (by norm_num)]
  have b : exp (10*μ)/(8:ℝ)^k≤exp (-90*ell-32*r-2) := by
    rw [poweq,← exp_sub]
    apply exp_le_exp.mpr
    nlinarith only [mass,depth,el,rp,
      mul_le_mul_of_nonneg_left log8 (Nat.cast_nonneg (α := ℝ) k)]
  have half : 2*exp (-2)≤1 := by
    rw [exp_neg,← div_eq_mul_inv]
    exact (div_le_one (exp_pos 2)).mpr (by linarith [add_one_le_exp 2])
  calc
    _ ≤ exp (-90*ell-32*r-2)+exp (-90*ell-32*r-2) := add_le_add a b
    _ = exp (-90*ell-32*r)*(2*exp (-2)) := by
      rw [show -90*ell-32*r-2=-90*ell-32*r+(-2) by ring,exp_add]
      ring
    _ ≤ _ := mul_le_of_le_one_right (exp_pos _).le half


private theorem slow_geom_affine_sum (a b : ℝ) (m : ℕ) :
    (∑ i∈range m,(a+b*(i:ℝ))/(2:ℝ)^i)+
      (2*a+2*b*((m:ℝ)+1))/(2:ℝ)^m=2*a+2*b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,Nat.cast_succ,pow_succ]
    have e : (a+b*(m:ℝ))/(2:ℝ)^m+
        (2*a+2*b*((m:ℝ)+1+1))/((2:ℝ)^m*2)=
          (2*a+2*b*((m:ℝ)+1))/(2:ℝ)^m := by
      field_simp <;> ring
    linarith only [ih,e]

/-- §3 (3), absolute floor error budget for dyadically decreasing logarithmic prime bands. -/
theorem slow_sieve_floor_budget (P : ℕ → Finset ℕ) (k : ℕ → ℕ)
    (m : ℕ) (V ell : ℝ) (vp : 0≤V) (el : 20≤ell)
    (depth : ∀ i<m, (k i:ℝ)≤64*ell+24*(i:ℝ)+101)
    (size : ∀ i<m, log (((P i).card:ℝ)+1)≤(5/4)*V/(2:ℝ)^i) :
    (∏ i∈range m,(((P i).card:ℝ)+1)^k i)≤exp (180*ell*V) := by
  let a := 64*ell+101
  have ep : 0≤ell := by linarith
  have ap : 0≤a := by unfold a; positivity
  have geom := slow_geom_affine_sum a 24 m
  have tail : 0≤(2*a+2*(24:ℝ)*((m:ℝ)+1))/(2:ℝ)^m := by positivity
  have sumBound : (∑ i∈range m,(a+24*(i:ℝ))/(2:ℝ)^i)≤2*a+48 := by
    linarith only [geom,tail]
  have budget : (∑ i∈range m,(k i:ℝ)*log (((P i).card:ℝ)+1))≤180*ell*V := by
    calc
      _ ≤ ∑ i∈range m,((5/4:ℝ)*V)*((a+24*(i:ℝ))/(2:ℝ)^i) := by
        apply sum_le_sum
        intro i hi
        have h := mem_range.mp hi
        have nn : 0≤log (((P i).card:ℝ)+1) :=
          log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (P i).card])
        have d : (k i:ℝ)≤a+24*(i:ℝ) := by unfold a; linarith [depth i h]
        calc
          _ ≤ (a+24*(i:ℝ))*((5/4)*V/(2:ℝ)^i) :=
            mul_le_mul d (size i h) nn (by positivity)
          _ = _ := by ring
      _ = ((5/4:ℝ)*V)*(∑ i∈range m,(a+24*(i:ℝ))/(2:ℝ)^i) := by rw [mul_sum]
      _ ≤ ((5/4:ℝ)*V)*(2*a+48) := mul_le_mul_of_nonneg_left sumBound (by positivity)
      _ ≤ _ := by
        have h : (5/4:ℝ)*(2*a+48)≤180*ell := by unfold a; linarith
        nlinarith only [mul_le_mul_of_nonneg_right h vp]
  calc
    _ = exp (∑ i∈range m,(k i:ℝ)*log (((P i).card:ℝ)+1)) := by
      rw [exp_sum]
      apply prod_congr rfl
      intro i _
      rw [exp_nat_mul,exp_log (by positivity)]
    _ ≤ _ := exp_le_exp.mpr budget

end Erdos708
