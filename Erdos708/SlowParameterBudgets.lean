import Erdos708.DenseGap
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace Erdos708
open Filter
noncomputable section

private theorem slow_budget_source_exponent (x t j : ℝ)
    (hj : j^2 ≤ 9*x^4) (ht : 1000*x^4 ≤ t)
    (h4 : x^2 ≤ x^4) (hx : x ≤ x^2) (h2 : 1 ≤ x^2) :
    j^2-t+2*x ≤ -t/2 := by
  linarith

private theorem slow_budget_floor_exponent (L t : ℝ) (h : 2*t ≤ L) :
    3*L/4 ≤ L-t/2 := by linarith

private theorem slow_budget_exp_margin (t y : ℝ) (ht : 1000*y ≤ t)
    (hy : 1 ≤ y) : 6 < t/4+1 := by linarith

set_option maxHeartbeats 2000000 in
/-- Uniform parameter budgets for the second-maximum argument, §§3–4.
The independent variable x is log (1+t); L is allowed to vary over the
entire original range t ≤ 2 log L.  No lower bound on the rate of t is used. -/
theorem slow_eventual_parameter_budgets :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ L : ℝ, 0 < L →
      Real.exp x-1 ≤ 2*Real.log L →
      let B := Real.exp x
      let t := B-1
      let κ := 1/x^2
      let k := ⌈2*x^2⌉₊
      let U := Real.exp (L/B^3)
      let P₀ := Real.exp (L*κ/4)
      let lam := 1/B
      let a := Real.exp (-t/(4*(k:ℝ)))
      let M := Real.exp L
      let n := M*Real.exp (-t)
      2 ≤ (k:ℝ)*κ ∧
      ((k:ℝ)+1)*(1/U) ≤ a ∧
      (3:ℝ)^(k+1)*a ≤ 1/2 ∧
      (k.factorial:ℝ)*(n*(Real.exp 1*8+t))+P₀^k+P₀^(k+1) < M*a^k/2 ∧
      2*a+(⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀) ≤ 1/8 ∧
      (k:ℝ)*(1/P₀) ≤ lam/2 ∧ lam/2 ≤ 1 ∧
      a ≤ (lam/2)^2*κ^2 ∧ 2*((k:ℝ)+1)*κ^2 ≤ 1 ∧
      Real.exp (200*x*(L/B^3)) < P₀ := by
  have grow : ∀ᶠ x : ℝ in Filter.atTop, (10000:ℝ) ≤ Real.exp x / x ^ (6:ℕ) :=
    (Real.tendsto_exp_div_pow_atTop 6).eventually
      (Filter.eventually_ge_atTop (10000:ℝ))
  filter_upwards [grow, Filter.eventually_ge_atTop (10:ℝ)] with x hx x10
  intro L Lp range B t κ k U P₀ lam a M n
  have xp : 0 < x := by linarith
  have x2 : 1 ≤ x^2 := by nlinarith only [mul_nonneg (show 0 ≤ x-1 by linarith) (show 0 ≤ x+1 by linarith)]
  have x4 : x^2 ≤ x^4 := by nlinarith only [x2,sq_nonneg (x^2-1)]
  have x6 : x^4 ≤ x^6 := by nlinarith [mul_nonneg (sub_nonneg.mpr x2) (sq_nonneg (x^2))]
  have xx : x ≤ x^2 := by nlinarith only [mul_nonneg (show 0 ≤ x-1 by linarith) xp.le]
  have Bp : 0 < B := Real.exp_pos _
  have Bbig : 10000*x^6 ≤ B := by
    exact (le_div_iff₀ (by positivity)).mp hx
  have tbig : 1000*x^4 ≤ t := by
    change 1000*x^4 ≤ B-1
    nlinarith only [Bbig,x6,x4,x2]
  have B100 : 100 ≤ B := by
    change 1000*x^4 ≤ B-1 at tbig
    nlinarith only [tbig,x4,x2]
  have tp : 0 < t := by linarith
  have kp : 0 < (k:ℝ) := by
    have h : 2*x^2 ≤ (k:ℝ) := Nat.le_ceil _
    nlinarith only [h,x2]
  have klo : 2*x^2 ≤ (k:ℝ) := Nat.le_ceil _
  have khi : (k:ℝ)+1 ≤ 3*x^2 := by
    have h : (k:ℝ) < 2*x^2+1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith [show 4 ≤ x^2 by nlinarith]
  have high : 2 ≤ (k:ℝ)*κ := by
    change 2 ≤ (k:ℝ)*(1/x^2)
    rw [mul_one_div]
    exact (le_div_iff₀ (by positivity)).mpr klo
  have Lbig : B^8 ≤ L := by
    have h : 8*x ≤ Real.log L := by
      change t ≤ 2*Real.log L at range
      nlinarith only [range,tbig,x4,xx,x2]
    calc
      B^8 = Real.exp (8*x) := by dsimp [B]; rw [← Real.exp_nat_mul]; norm_num
      _ ≤ L := by rw [← Real.exp_log Lp]; exact Real.exp_le_exp.mpr h
  have Btwo : 2*B ≤ B^2 := by nlinarith only [mul_nonneg (show 0 ≤ B-2 by linarith) Bp.le]
  have BL : B ≤ L := by
    have h : B ≤ B^8 := by
      calc
        B = B^1 := by ring
        _ ≤ B^8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    exact h.trans Lbig
  have Lstrong : B^2 ≤ L/B^3 := by
    apply (le_div_iff₀ (by positivity)).2
    calc
      B^2*B^3 = B^5 := by ring
      _ ≤ B^8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      _ ≤ L := Lbig
  have Pexp : 2*x ≤ L*κ/4 := by
    have h : 8*x^3 ≤ L := by
      have hb : 8*x^3 ≤ B := by
        have h3 : x^3 ≤ x^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ x by linarith)) (show 0 ≤ x^3 by positivity)]
        change 1000*x^4 ≤ B-1 at tbig
        nlinarith only [h3,tbig,x4,x2]
      exact hb.trans BL
    change 2*x ≤ L*(1/x^2)/4
    rw [mul_one_div, div_div]
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [h]
  have Pbig : B^2 ≤ P₀ := by
    calc
      B^2 = Real.exp (2*x) := by dsimp [B]; rw [← Real.exp_nat_mul]; norm_num
      _ ≤ P₀ := Real.exp_le_exp.mpr Pexp
  have Pp : 0 < P₀ := Real.exp_pos _
  have Up : 0 < U := Real.exp_pos _
  have ap : 0 < a := Real.exp_pos _
  have Mp : 0 < M := Real.exp_pos _
  have lampos : 0 < lam := by positivity
  have aExp : 100*x^2 ≤ t/(4*(k:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).2
    have h := mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ 3*x^2 by linarith) (show 0 ≤ 400*x^2 by positivity)
    -- The stronger growth bound gives ample room for the exponent.
    have tt : 2000*x^4 ≤ t := by
      change 2000*x^4 ≤ B-1
      nlinarith only [Bbig,x6,x4,x2]
    nlinarith only [h,tt,sq_nonneg (x^2)]
  have aSmall : a ≤ Real.exp (- (6*x+2)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]
    linarith only [aExp,xx,x2,x10]
  have aLam : a ≤ lam := by
    calc
      a ≤ Real.exp (- (6*x+2)) := aSmall
      _ ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      _ = lam := by dsimp [lam,B]; rw [Real.exp_neg,one_div]
  have invP : 1/P₀ ≤ 1/B := by
    apply one_div_le_one_div_of_le Bp
    exact (show B ≤ B^2 by linarith only [Btwo,Bp]).trans Pbig
  have room : ((k:ℝ)+1)*(1/U) ≤ a := by
    have h₁ : (k:ℝ)+1 ≤ Real.exp ((k:ℝ)+1) := by linarith [Real.add_one_le_exp ((k:ℝ)+1)]
    have h₂ : (k:ℝ)+1+t/(4*(k:ℝ)) ≤ L/B^3 := by
      have kt : 1 ≤ (k:ℝ) := by nlinarith only [klo,x2]
      have ht : t/(4*(k:ℝ)) ≤ t := by
        apply (div_le_iff₀ (by positivity)).2
        nlinarith only [mul_nonneg tp.le (sub_nonneg.mpr kt),tp.le]
      have kb : (k:ℝ)+1 ≤ B := by
        change 1000*x^4 ≤ B-1 at tbig
        nlinarith only [khi,tbig,x4,x2]
      have htB : t ≤ B := by change B-1 ≤ B; linarith
      linarith only [ht,kb,htB,Lstrong,Btwo]
    calc
      _ ≤ Real.exp ((k:ℝ)+1)*(1/U) := mul_le_mul_of_nonneg_right h₁ (by positivity)
      _ = Real.exp ((k:ℝ)+1-L/B^3) := by
        dsimp [U]; rw [one_div, ← Real.exp_neg, ← Real.exp_add] <;> congr 1 <;> ring
      _ ≤ a := by
        apply Real.exp_le_exp.mpr
        rw [neg_div]
        linarith only [h₂]
  have tail : (3:ℝ)^(k+1)*a ≤ 1/2 := by
    have h₁ : (3:ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3:ℝ)]
    calc
      _ ≤ (Real.exp 3)^(k+1)*a :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) h₁ (k+1)) ap.le
      _ = Real.exp (3*((k:ℝ)+1)-t/(4*(k:ℝ))) := by
        dsimp [a]; rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
      _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [aExp,khi,x2])
      _ ≤ 1/2 := by
        simpa only [Real.exp_neg,one_div] using
          (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2)
            (show 2 ≤ Real.exp 1 by linarith only [Real.add_one_le_exp (1:ℝ)]))
  have fact : (k.factorial:ℝ) ≤ Real.exp ((k:ℝ)^2) := by
    have h : (k.factorial:ℝ) ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
    calc
      _ ≤ (k:ℝ)^k := h
      _ ≤ (Real.exp (k:ℝ))^k :=
        pow_le_pow_left₀ kp.le (by linarith only [Real.add_one_le_exp (k:ℝ)]) k
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have source : (k.factorial:ℝ)*(n*(Real.exp 1*8+t)) ≤ M*Real.exp (-t/2) := by
    have e1 : Real.exp 1 ≤ B := Real.exp_le_exp.mpr (by linarith)
    have hcost : Real.exp 1*8+t ≤ B^2 := by
      have htB : t ≤ B := by change B-1 ≤ B; linarith
      nlinarith only [e1,htB, mul_nonneg (show 0 ≤ B-10 by linarith) Bp.le]
    have hcost' : Real.exp 1*8+t ≤ Real.exp (2*x) := by
      calc
        _ ≤ B^2 := hcost
        _ = _ := by dsimp [B]; rw [← Real.exp_nat_mul]; norm_num
    have ksq : (k:ℝ)^2 ≤ 9*x^4 := by
      nlinarith only [mul_nonneg (show 0 ≤ 3*x^2-(k:ℝ) by linarith) (show 0 ≤ 3*x^2+(k:ℝ) by positivity)]
    calc
      _ ≤ Real.exp ((k:ℝ)^2)*(n*Real.exp (2*x)) := by
        apply mul_le_mul fact (mul_le_mul_of_nonneg_left hcost' (by positivity)) (by positivity) (by positivity)
      _ = M*Real.exp ((k:ℝ)^2-t+2*x) := by
        change Real.exp ((k:ℝ)^2)*(M*Real.exp (-t)*Real.exp (2*x)) = _
        rw [show (k:ℝ)^2-t+2*x = (k:ℝ)^2+(-t)+2*x by ring, Real.exp_add, Real.exp_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (slow_budget_source_exponent x t (k:ℝ) ksq tbig x4 xx x2)) Mp.le
  have floorTerm (j : ℕ) (hj : (j:ℝ) ≤ 3*x^2) : P₀^j ≤ M*Real.exp (-t/2) := by
    have h : (j:ℝ)*(L*κ/4) ≤ 3*L/4 := by
      change (j:ℝ)*(L*(1/x^2)/4) ≤ 3*L/4
      have h' := mul_le_mul_of_nonneg_right hj (show 0 ≤ L by positivity)
      rw [mul_one_div, div_div, ← mul_div_assoc]
      apply (div_le_div_iff₀ (show 0 < x^2*4 by positivity) (by norm_num : (0:ℝ) < 4)).2
      nlinarith only [h']
    have hL : 2*t ≤ L := by
      have hh : B^2 ≤ L := (pow_le_pow_right₀ (by linarith : 1 ≤ B) (by norm_num : (2:ℕ) ≤ 8)).trans Lbig
      change 2*(B-1) ≤ L
      linarith only [hh,Btwo]
    calc
      _ = Real.exp ((j:ℝ)*(L*κ/4)) := by dsimp [P₀]; rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (L-t/2) := Real.exp_le_exp.mpr (h.trans (slow_budget_floor_exponent L t hL))
      _ = _ := by dsimp [M]; rw [← Real.exp_add]; congr 1; ring
  have aPower : a^k = Real.exp (-t/4) := by
    dsimp [a]; rw [← Real.exp_nat_mul]; congr 1; field_simp [ne_of_gt kp] <;> ring
  have budget : (k.factorial:ℝ)*(n*(Real.exp 1*8+t))+P₀^k+P₀^(k+1) < M*a^k/2 := by
    have j₁ := floorTerm k (by linarith only [khi])
    have j₂ := floorTerm (k+1) (by push_cast; exact khi)
    have h : 6*Real.exp (-t/2) < Real.exp (-t/4) := by
      have h₁ : 6 < Real.exp (t/4) := by
        calc
          6 < t/4+1 := slow_budget_exp_margin t (x^4) tbig (x2.trans x4)
          _ ≤ Real.exp (t/4) := by linarith only [Real.add_one_le_exp (t/4)]
      calc
        _ < Real.exp (t/4)*Real.exp (-t/2) := mul_lt_mul_of_pos_right h₁ (Real.exp_pos _)
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    rw [aPower]
    linarith only [source,j₁,j₂,mul_lt_mul_of_pos_left h Mp]
  have floorκ : (⌊1/κ^2⌋₊:ℝ) ≤ x^4 := by
    apply (Nat.floor_le (by positivity : 0 ≤ 1/κ^2)).trans
    have eq : 1/κ^2 = x^4 := by dsimp [κ]; field_simp [ne_of_gt xp] <;> ring
    exact eq.le
  have sparse : 2*a+(⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀) ≤ 1/8 := by
    have h := mul_le_mul (show (⌊1/κ^2⌋₊:ℝ)+1 ≤ x^4+1 by linarith)
      (show lam+1/P₀ ≤ 2*(1/B) by change 1/B+1/P₀ ≤ 2*(1/B); linarith only [invP]) (by positivity) (by positivity)
    push_cast
    have hh : 2*(1/B)+(x^4+1)*(2*(1/B)) ≤ 1/8 := by
      calc
        _ = (2+2*(x^4+1))/B := by ring
        _ ≤ 1/8 := (div_le_iff₀ Bp).2 (by nlinarith only [Bbig,x6,x4,x2])
    have ha : a ≤ 1/B := aLam
    exact (add_le_add (mul_le_mul_of_nonneg_left ha (by norm_num)) h).trans hh
  have loss : (k:ℝ)*(1/P₀) ≤ lam/2 := by
    have h := one_div_le_one_div_of_le (show 0 < B^2 by positivity) Pbig
    calc
      _ ≤ (k:ℝ)*(1/B^2) := mul_le_mul_of_nonneg_left h kp.le
      _ ≤ lam/2 := by
        change (k:ℝ)*(1/B^2) ≤ (1/B)/2
        rw [mul_one_div, div_div]
        apply (div_le_div_iff₀ (show 0 < B^2 by positivity) (show 0 < B*2 by positivity)).2
        have hkB : 2*(k:ℝ) ≤ B := by nlinarith only [khi,Bbig,x6,x4,x2]
        nlinarith only [mul_le_mul_of_nonneg_right hkB Bp.le]
  have unit : lam/2 ≤ 1 := by
    change (1/B)/2 ≤ 1
    rw [div_div]
    apply (div_le_iff₀ (show 0 < B*2 by positivity)).2
    linarith
  have scale : a ≤ (lam/2)^2*κ^2 := by
    have ex : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    have ex4 : x^4 ≤ B^4 := pow_le_pow_left₀ xp.le ex _
    have c : 4 ≤ Real.exp 2 := by
      have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 2
      rw [← Real.exp_nat_mul] at hh
      norm_num at hh
      exact hh
    have den : 4*B^2*x^4 ≤ Real.exp (6*x+2) := by
      calc
        _ ≤ Real.exp 2*B^2*B^4 := by gcongr
        _ = _ := by dsimp [B]; rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; norm_num; ring
    calc
      a ≤ Real.exp (-(6*x+2)) := aSmall
      _ ≤ 1/(4*B^2*x^4) := by
        simpa only [Real.exp_neg,one_div] using
          (one_div_le_one_div_of_le (by positivity : 0 < 4*B^2*x^4) den)
      _ = (lam/2)^2*κ^2 := by dsimp [lam,κ]; field_simp [ne_of_gt Bp,ne_of_gt xp] <;> ring
  have small : 2*((k:ℝ)+1)*κ^2 ≤ 1 := by
    change 2*((k:ℝ)+1)*(1/x^2)^2 ≤ 1
    have xx6 : 6*x^2 ≤ x^4 := by
      nlinarith [mul_nonneg (show 0 ≤ x^2-6 by nlinarith) (sq_nonneg x)]
    rw [div_pow, one_pow, mul_one_div]
    apply (div_le_iff₀ (show 0 < (x^2)^2 by positivity)).2
    nlinarith only [khi,xx6]
  have Hfit : Real.exp (200*x*(L/B^3)) < P₀ := by
    apply Real.exp_lt_exp.mpr
    change 200*x*(L/B^3) < L*(1/x^2)/4
    have h : 800*x^3 < B^3 := by
      have hh : x^3 ≤ x^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr (show 1 ≤ x by linarith)) (show 0 ≤ x^3 by positivity)]
      have hb : 800*x^3 < B := by nlinarith only [Bbig,x6,x4,hh,x2]
      exact hb.trans_le (show B ≤ B^3 from calc
        B = B^1 := by ring
        _ ≤ B^3 := pow_le_pow_right₀ (by linarith) (by norm_num))
    have h' := mul_lt_mul_of_pos_right h Lp
    rw [mul_one_div, div_div, ← mul_div_assoc]
    apply (div_lt_div_iff₀ (show 0 < B^3 by positivity) (show 0 < x^2*4 by positivity)).2
    nlinarith only [h']
  exact ⟨high,room,tail,budget,sparse,loss,unit,scale,small,Hfit⟩


set_option maxHeartbeats 2000000 in
/-- Uniform vanishing of the normalized parameter errors. The constant C is
arbitrary, so the sieve cutoff dominates every fixed power of log M. -/
theorem slow_eventual_parameter_limits (ε C : ℝ) (ep : 0 < ε) (Cp : 0 ≤ C) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ L : ℝ, 0 < L →
      Real.exp x-1 ≤ 2*Real.log L →
      let B := Real.exp x
      let t := B-1
      let κ := 1/x^2
      let k := ⌈2*x^2⌉₊
      let V := L/B^3
      let P₀ := Real.exp (L*κ/4)
      let lam := 1/B
      let a := Real.exp (-t/(4*(k:ℝ)))
      κ*x ≤ ε ∧ x^3 ≤ ε*t ∧ C*Real.log L ≤ V ∧
      200*x/B^3 ≤ ε ∧ 1/B^3 ≤ ε ∧ B*a ≤ ε ∧
      2*a+(⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀) ≤ ε ∧
      2*((k:ℝ)+1)*κ^2 ≤ ε := by
  let K : ℝ := max 10000 (max (2*C) (1000/ε))
  have Kbase : 10000 ≤ K := le_max_left _ _
  have Kc : 2*C ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have Ke : 1000/ε ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  have Kp : 0 ≤ K := by linarith only [Kbase]
  have grow : ∀ᶠ x : ℝ in Filter.atTop, K ≤ Real.exp x / x ^ (6:ℕ) :=
    (Real.tendsto_exp_div_pow_atTop 6).eventually (Filter.eventually_ge_atTop K)
  filter_upwards [slow_eventual_parameter_budgets,grow,
    Filter.eventually_ge_atTop (10:ℝ),Filter.eventually_ge_atTop (10/ε)] with x budget hx x10 xe
  intro L Lp range B t κ k V P₀ lam a
  have xp : 0 < x := by linarith only [x10]
  have x1 : 1 ≤ x := by linarith only [x10]
  have x2 : 1 ≤ x^2 := by nlinarith only [mul_nonneg (show 0 ≤ x-1 by linarith only [x1]) (show 0 ≤ x+1 by linarith only [xp])]
  have x4 : x^2 ≤ x^4 := by nlinarith only [x2,sq_nonneg (x^2-1)]
  have x6 : x^4 ≤ x^6 := by nlinarith only [mul_nonneg (sub_nonneg.mpr x2) (sq_nonneg (x^2))]
  have xx : x ≤ x^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr x1) xp.le]
  have Bp : 0 < B := Real.exp_pos _
  have Bbig : K*x^6 ≤ B := (le_div_iff₀ (by positivity)).mp hx
  have Bbase : 10000*x^6 ≤ B := (mul_le_mul_of_nonneg_right Kbase (by positivity)).trans Bbig
  have B100 : 100 ≤ B := by linarith only [Bbase,x2,x4,x6]
  have B1 : 1 ≤ B := by linarith only [B100]
  have Bc : 2*C ≤ B := Kc.trans ((le_mul_of_one_le_right Kp (by linarith only [x2,x4,x6])).trans Bbig)
  have be : (1000/ε)*x^6 ≤ B := (mul_le_mul_of_nonneg_right Ke (by positivity)).trans Bbig
  have epsB : 1000*x^6 ≤ ε*B := by
    have h := mul_le_mul_of_nonneg_left be ep.le
    have eq : ε*((1000/ε)*x^6) = 1000*x^6 := by field_simp [ep.ne'] <;> ring
    rwa [eq] at h
  have epsB0 : 1000 ≤ ε*B := by linarith only [epsB,x2,x4,x6]
  have epsx : 10 ≤ ε*x := by
    have h := (div_le_iff₀ ep).mp xe
    linarith only [h]
  have tbig : 1000*x^4 ≤ t := by
    change 1000*x^4 ≤ B-1
    linarith only [Bbase,x6,x4,x2]
  have kap : 0 < κ := by positivity
  have kap1 : κ ≤ 1 := by
    change 1/x^2 ≤ 1
    exact (div_le_iff₀ (by positivity)).2 (by simpa using x2)
  have k1 : (1:ℝ) ≤ k := by
    have h : 2*x^2 ≤ (k:ℝ) := Nat.le_ceil _
    linarith only [h,x2]
  have khi : (k:ℝ)+1 ≤ 3*x^2 := by
    have h : (k:ℝ) < 2*x^2+1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 2 ≤ x^2 := by nlinarith only [mul_nonneg (show 0 ≤ x-2 by linarith only [x10]) (show 0 ≤ x+2 by linarith only [xp])]
    linarith only [h,h2]
  have lp : 0 < lam := by positivity
  have l1 : lam ≤ 1 := by
    change 1/B ≤ 1
    exact (div_le_iff₀ Bp).2 (by simpa using B1)
  have leps : lam ≤ ε := by
    change 1/B ≤ ε
    exact (div_le_iff₀ Bp).2 (by linarith only [epsB0])
  obtain ⟨_,_,_,_,_,loss,_,scale,_,_⟩ := budget L Lp range
  have a2 : a ≤ lam^2 := by
    apply scale.trans
    have h : (lam/2)^2 ≤ lam^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [lp]) 2
    have hκ : κ^2 ≤ 1 := by simpa using pow_le_pow_left₀ kap.le kap1 2
    calc
      _ ≤ lam^2*1 := mul_le_mul h hκ (by positivity) (by positivity)
      _ = _ := by ring
  have a1 : a ≤ lam := a2.trans (by nlinarith only [mul_nonneg lp.le (sub_nonneg.mpr l1)])
  have invP : 1/P₀ ≤ lam := by
    calc
      _ ≤ (k:ℝ)*(1/P₀) := le_mul_of_one_le_left (by positivity) k1
      _ ≤ lam/2 := loss
      _ ≤ lam := by linarith only [lp]
  have core : κ*x ≤ ε := by
    calc
      κ*x = 1/x := by dsimp [κ]; field_simp [xp.ne'] <;> ring
      _ ≤ ε := (div_le_iff₀ xp).2 (by linarith only [epsx])
  have cub : x^3 ≤ ε*t := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ ε*x by linarith only [epsx]) (show 0 ≤ x^3 by positivity)
    have ht : x^4 ≤ t := by linarith only [tbig,x2,x4]
    nlinarith only [h,mul_le_mul_of_nonneg_left ht ep.le]
  have cutoff : C*Real.log L ≤ V := by
    have D : 8*x ≤ Real.log L := by
      change t ≤ 2*Real.log L at range
      linarith only [range,tbig,xx,x4,x2]
    let R := Real.exp (Real.log L/2)
    have Rp : 0 < R := Real.exp_pos _
    have R2 : R*R = L := by
      dsimp [R]; rw [← Real.exp_add,show Real.log L/2+Real.log L/2 = Real.log L by ring,Real.exp_log Lp]
    have R4 : B^4 ≤ R := by
      calc
        B^4 = Real.exp (4*x) := by dsimp [B]; rw [← Real.exp_nat_mul]; norm_num
        _ ≤ R := Real.exp_le_exp.mpr (by linarith only [D])
    have logR : Real.log L ≤ 2*R := by
      dsimp [R]; linarith only [Real.add_one_le_exp (Real.log L/2)]
    have fit : B*R ≤ V := by
      change B*R ≤ L/B^3
      apply (le_div_iff₀ (by positivity)).2
      calc
        B*R*B^3 = B^4*R := by ring
        _ ≤ R*R := mul_le_mul_of_nonneg_right R4 Rp.le
        _ = L := R2
    calc
      _ ≤ C*(2*R) := mul_le_mul_of_nonneg_left logR Cp
      _ = (2*C)*R := by ring
      _ ≤ B*R := mul_le_mul_of_nonneg_right Bc Rp.le
      _ ≤ V := fit
  have expx : x ≤ B := by
    change x ≤ Real.exp x
    linarith only [Real.add_one_le_exp x]
  have BB : B ≤ B^2 := by nlinarith only [mul_nonneg Bp.le (sub_nonneg.mpr B1)]
  have epscube : 1000*B^2 ≤ ε*B^3 := by
    have h := mul_le_mul_of_nonneg_right epsB0 (sq_nonneg B)
    nlinarith only [h]
  have H : 200*x/B^3 ≤ ε := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [expx,BB,epscube,Bp]
  have Vfrac : 1/B^3 ≤ ε := by
    apply (div_le_iff₀ (by positivity)).2
    linarith only [epscube,BB,B100]
  have rarity : B*a ≤ ε := by
    calc
      _ ≤ B*lam^2 := mul_le_mul_of_nonneg_left a2 Bp.le
      _ = lam := by dsimp [lam]; field_simp [Bp.ne'] <;> ring
      _ ≤ ε := leps
  have floorκ : (⌊1/κ^2⌋₊:ℝ) ≤ x^4 := by
    apply (Nat.floor_le (by positivity : 0 ≤ 1/κ^2)).trans
    have eq : 1/κ^2 = x^4 := by dsimp [κ]; field_simp [xp.ne'] <;> ring
    exact eq.le
  have rare : 2*a+(⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀) ≤ ε := by
    push_cast
    have h := mul_le_mul (show (⌊1/κ^2⌋₊:ℝ)+1 ≤ x^4+1 by linarith only [floorκ])
      (show lam+1/P₀ ≤ 2*lam by linarith only [invP]) (by positivity) (by positivity)
    have h' : 2*lam+(x^4+1)*(2*lam) ≤ ε := by
      change 2*(1/B)+(x^4+1)*(2*(1/B)) ≤ ε
      calc
        _ = (2+2*(x^4+1))/B := by ring
        _ ≤ ε := (div_le_iff₀ Bp).2 (by linarith only [epsB,x2,x4,x6])
    linarith only [a1,h,h']
  have err : 2*((k:ℝ)+1)*κ^2 ≤ ε := by
    change 2*((k:ℝ)+1)*(1/x^2)^2 ≤ ε
    rw [div_pow,one_pow,mul_one_div]
    apply (div_le_iff₀ (show 0 < (x^2)^2 by positivity)).2
    have h := mul_le_mul_of_nonneg_right epsx xp.le
    have h2 : 6 ≤ ε*x^2 := by nlinarith only [h,x1]
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
    nlinarith only [h3,khi]
  exact ⟨core,cub,cutoff,H,Vfrac,rarity,rare,err⟩


/-- §§4, 6, 8: the actual rare-pool and relative sieve errors remain
vanishing after multiplication by any fixed power of ell = log (1+t).
This is needed with the improved unsaturated penalty budget O(n ell),
rather than the initial O(n B) budget. Uniform over the original range. -/
theorem slow_eventual_weighted_rare_errors (m : ℕ) (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ L : ℝ, 0 < L →
      Real.exp x-1 ≤ 2*Real.log L →
      let B := Real.exp x
      let t := B-1
      let κ := 1/x^2
      let k := ⌈2*x^2⌉₊
      let P₀ := Real.exp (L*κ/4)
      let lam := 1/B
      let a := Real.exp (-t/(4*(k:ℝ)))
      x^m*(2*a+(⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀)) ≤ ε ∧
        x^m*Real.exp (-90*x) ≤ ε ∧ x^m/B^3 ≤ ε := by
  have grow : ∀ᶠ x : ℝ in Filter.atTop, 6/ε ≤ Real.exp x/x^(m+4) :=
    (Real.tendsto_exp_div_pow_atTop (m+4)).eventually
      (Filter.eventually_ge_atTop (6/ε))
  filter_upwards [slow_eventual_parameter_budgets,grow,
    Filter.eventually_ge_atTop (10:ℝ)] with x budget hx x10
  intro L Lp range B t κ k P₀ lam a
  have xp : 0 < x := by linarith
  have x1 : 1 ≤ x := by linarith
  have x4 : 1 ≤ x^4 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) x1 4
  have Bp : 0 < B := Real.exp_pos _
  have B1 : 1 ≤ B := by
    change 1 ≤ Real.exp x
    linarith only [Real.add_one_le_exp x,xp]
  have lp : 0 < lam := by positivity
  have lu : lam ≤ 1 := by
    change 1/B ≤ 1
    exact (div_le_iff₀ Bp).mpr (by simpa using B1)
  have kap : 0 < κ := by positivity
  have kap1 : κ ≤ 1 := by
    change 1/x^2 ≤ 1
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith only [x10,sq_nonneg (x-10)])
  have k1 : (1:ℝ) ≤ k := by
    have h : 2*x^2 ≤ (k:ℝ) := Nat.le_ceil _
    nlinarith only [h,x10,sq_nonneg (x-10)]
  obtain ⟨_,_,_,_,_,loss,_,sc,_,_⟩ := budget L Lp range
  have a2 : a ≤ lam^2 := by
    apply sc.trans
    have h : (lam/2)^2 ≤ lam^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith only [lp]) 2
    have hκ : κ^2 ≤ 1 := by simpa using pow_le_pow_left₀ kap.le kap1 2
    calc
      _ ≤ lam^2*1 := mul_le_mul h hκ (by positivity) (by positivity)
      _ = _ := by ring
  have a1 : a ≤ lam := a2.trans (by nlinarith only [mul_nonneg lp.le (sub_nonneg.mpr lu)])
  have invP : 1/P₀ ≤ lam := by
    calc
      _ ≤ (k:ℝ)*(1/P₀) := le_mul_of_one_le_left (by positivity) k1
      _ ≤ lam/2 := loss
      _ ≤ lam := by linarith only [lp]
  have floorκ : (⌊1/κ^2⌋₊:ℝ) ≤ x^4 := by
    apply (Nat.floor_le (by positivity : 0 ≤ 1/κ^2)).trans
    have eq : 1/κ^2 = x^4 := by dsimp [κ]; field_simp [xp.ne'] <;> ring
    exact eq.le
  have rare : 2*a+(⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀) ≤ 6*x^4/B := by
    push_cast
    have h := mul_le_mul (show (⌊1/κ^2⌋₊:ℝ)+1 ≤ x^4+1 by linarith only [floorκ])
      (show lam+1/P₀ ≤ 2*lam by linarith only [invP]) (by positivity) (by positivity)
    calc
      _ ≤ 2*lam+(x^4+1)*(2*lam) := by linarith only [a1,h]
      _ = (2+2*(x^4+1))/B := by dsimp [lam]; ring
      _ ≤ 6*x^4/B := by
        exact div_le_div_of_nonneg_right (by linarith only [x4]) Bp.le
  have bound : 6*x^(m+4)/B ≤ ε := by
    have h := (le_div_iff₀ (show 0 < x^(m+4) by positivity)).mp hx
    apply (div_le_iff₀ Bp).mpr
    have h' := mul_le_mul_of_nonneg_left h ep.le
    have eq : ε*((6/ε)*x^(m+4)) = 6*x^(m+4) := by field_simp [ep.ne'] <;> ring
    rw [eq] at h'
    exact h'
  have small : x^m/B ≤ ε := by
    apply le_trans _ bound
    rw [pow_add]
    apply div_le_div_of_nonneg_right _ Bp.le
    have h := mul_le_mul_of_nonneg_left x4 (show 0 ≤ x^m by positivity)
    nlinarith only [h,show 0 ≤ x^m by positivity]
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ x^m*(6*x^4/B) := mul_le_mul_of_nonneg_left rare (by positivity)
      _ = 6*x^(m+4)/B := by rw [pow_add]; ring
      _ ≤ ε := bound
  · have h : Real.exp (-90*x) ≤ 1/B := by
      change Real.exp (-90*x) ≤ 1/Real.exp x
      rw [one_div,← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith only [xp])
    calc
      _ ≤ x^m*(1/B) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = x^m/B := by ring
      _ ≤ ε := small
  · have B3 : B ≤ B^3 := by
      calc
        B = B^1 := by ring
        _ ≤ B^3 := pow_le_pow_right₀ B1 (by norm_num)
    exact (div_le_div_of_nonneg_left (by positivity) Bp B3).trans small


/-- §6: subexponential cofactor growth and every fixed logarithmic
power are absorbed by the available exponential density saving. -/
theorem slow_eventual_log_square_error (C : ℝ) (m : ℕ) (ε : ℝ)
    (cn : 0 ≤ C) (ep : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (C*(Real.log x)^2)*x^m/Real.exp x ≤ ε := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp
    ((Real.tendsto_exp_div_pow_atTop 2).eventually
      (Filter.eventually_ge_atTop (4*(C+1))))
  have grow : ∀ᶠ x : ℝ in Filter.atTop, 1/ε^2 ≤ Real.exp x/x^(2*m) :=
    (Real.tendsto_exp_div_pow_atTop (2*m)).eventually
      (Filter.eventually_ge_atTop (1/ε^2))
  filter_upwards [grow,Filter.eventually_ge_atTop (Real.exp (max Y 1))] with x hx hge
  have xp : 0 < x := (Real.exp_pos _).trans_le hge
  have yge : max Y 1 ≤ Real.log x := by
    apply Real.exp_le_exp.mp
    rwa [Real.exp_log xp]
  have yp : 0 < Real.log x := by linarith only [(le_max_right Y 1).trans yge]
  have h := hY (Real.log x) ((le_max_left Y 1).trans yge)
  change 4*(C+1) ≤ Real.exp (Real.log x)/(Real.log x)^2 at h
  rw [Real.exp_log xp] at h
  have logBound := (le_div_iff₀ (show 0 < (Real.log x)^2 by positivity)).mp h
  have half : C*(Real.log x)^2 ≤ x/2 := by
    nlinarith only [logBound,sq_nonneg (Real.log x),xp]
  have power := (le_div_iff₀ (show 0 < x^(2*m) by positivity)).mp hx
  have power' : x^(2*m) ≤ ε^2*Real.exp x := by
    have hh := mul_le_mul_of_nonneg_left power (sq_nonneg ε)
    have eq : ε^2*((1/ε^2)*x^(2*m))=x^(2*m) := by field_simp [ep.ne'] <;> ring
    rwa [eq] at hh
  have expSq : (Real.exp (x/2))^2 = Real.exp x := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num <;> ring
  have square : (x^m)^2 ≤ (ε*Real.exp (x/2))^2 := by
    rw [← pow_mul,mul_comm m 2,mul_pow,expSq]
    exact power'
  have root : x^m ≤ ε*Real.exp (x/2) := by
    by_cases hle : x^m ≤ ε*Real.exp (x/2)
    · exact hle
    · have hlt : ε*Real.exp (x/2) < x^m := lt_of_not_ge hle
      have hh := mul_pos (sub_pos.mpr hlt)
        (show 0 < x^m+ε*Real.exp (x/2) by positivity)
      nlinarith only [square,hh]
  calc
    _ ≤ Real.exp (x/2)*x^m/Real.exp x :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr half) (by positivity)) (by positivity)
    _ = x^m/Real.exp (x/2) := by
      rw [← expSq]
      field_simp [Real.exp_ne_zero (x/2)] <;> ring
    _ ≤ ε := (div_le_iff₀ (Real.exp_pos _)).mpr root


/-- §§3, 8: actual retained smooth profiles satisfy the boundary sieve scales uniformly in the original density range. -/
theorem slow_eventual_boundary_cutoff_scales :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ (M h U : ℕ),
      1 < M → 0 < h → h^2 ≤ M → 0 < U →
      Real.exp x-1 ≤ 2*Real.log (Real.log (M:ℝ)) →
      (U:ℝ) ≤ Real.exp (Real.log (M:ℝ)/(Real.exp x)^3) →
      let P₀ := Real.exp (Real.log (M:ℝ)*(1/x^2)/4)
      (U:ℝ)^2 ≤ (M:ℝ)/h ∧
        P₀^3 ≤ (M:ℝ)/h ∧
        Real.exp (200*x*Real.log (U:ℝ)) ≤ P₀ := by
  filter_upwards [slow_eventual_parameter_budgets,
    Filter.eventually_ge_atTop (21:ℝ)] with x budget x21
  intro M h U mp hp hs up range upper P₀
  let L := Real.log (M:ℝ)
  let B := Real.exp x
  let S := Real.exp (L/2)
  have mr : (1:ℝ) < M := by exact_mod_cast mp
  have hr : (0:ℝ) < h := by exact_mod_cast hp
  have ur : (0:ℝ) < U := by exact_mod_cast up
  have Lp : 0 < L := Real.log_pos mr
  have xp : 0 < x := by linarith
  have sq : S^2 = (M:ℝ) := by
    dsimp [S]
    rw [← Real.exp_nat_mul]
    have eq : ((2:ℕ):ℝ)*(L/2) = L := by push_cast; ring
    rw [eq]
    exact Real.exp_log (lt_trans zero_lt_one mr)
  have hsq : (h:ℝ)^2 ≤ (M:ℝ) := by exact_mod_cast hs
  have hS : (h:ℝ) ≤ S := by
    by_contra! gt
    have pos := mul_pos (sub_pos.mpr gt) (show 0 < (h:ℝ)+S by positivity)
    nlinarith only [hsq,sq,pos]
  have SN : S ≤ (M:ℝ)/h := by
    apply (le_div_iff₀ hr).mpr
    calc
      _ ≤ S*S := mul_le_mul_of_nonneg_left hS (by positivity)
      _ = (M:ℝ) := by nlinarith only [sq]
  have B4 : 4 ≤ B^3 := by
    have bb : 4 ≤ B := by
      dsimp [B]
      linarith only [x21,Real.add_one_le_exp x]
    exact bb.trans (calc
      B = B^1 := by ring
      _ ≤ B^3 := pow_le_pow_right₀ (by linarith only [bb]) (by norm_num))
  have expU : 2*(L/B^3) ≤ L/2 := by
    calc
      _ = (2*L)/B^3 := by ring
      _ ≤ L/2 := (div_le_iff₀ (show 0 < B^3 by positivity)).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_left B4 (show 0 ≤ L/2 by positivity)])
  have expP : 3*(L*(1/x^2)/4) ≤ L/2 := by
    have x2 : 3 ≤ 2*x^2 := by
      nlinarith only [x21,sq_nonneg (x-21)]
    calc
      _ = (3*L/4)/x^2 := by ring
      _ ≤ L/2 := (div_le_iff₀ (show 0 < x^2 by positivity)).mpr
        (by nlinarith only [mul_le_mul_of_nonneg_right x2 Lp.le])
  have usq : (U:ℝ)^2 ≤ S := by
    calc
      _ ≤ (Real.exp (L/B^3))^2 := pow_le_pow_left₀ ur.le upper 2
      _ = Real.exp (2*(L/B^3)) := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ S := Real.exp_le_exp.mpr expU
  have psq : P₀^3 ≤ S := by
    change (Real.exp (L*(1/x^2)/4))^3 ≤ S
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by push_cast; exact expP)
  obtain ⟨_,_,_,_,_,_,_,_,_,star⟩ := budget L Lp range
  have lu : Real.log (U:ℝ) ≤ L/B^3 := by
    calc
      _ ≤ Real.log (Real.exp (L/B^3)) := Real.log_le_log ur upper
      _ = _ := Real.log_exp _
  have star' : Real.exp (200*x*(L/B^3)) ≤ P₀ := by
    exact star.le
  refine ⟨usq.trans SN,psq.trans SN,?_⟩
  exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left lu (by positivity))).trans star'

/-- §6: the original retained profile and anchor size bounds give both
long-bank scales, uniformly without a factor log log M. -/
theorem slow_low_rank_quotient_scales
    (M h U p d : ℕ) (x T : ℝ)
    (mp : 1 < M) (hp : 0 < h) (up : 0 < U)
    (pp : 0 < p) (pd : p ≤ d) (hs : h^2 ≤ M)
    (x31 : 31 ≤ x) (tp : 0 < T)
    (upper : (U:ℝ) ≤ Real.exp (Real.log (M:ℝ)/(Real.exp x)^3))
    (dc : (d:ℝ)^3 ≤ ((M:ℝ)/h)^2)
    (sqT : T^2 = (M:ℝ)/(h*p:ℕ)) :
    Real.exp (Real.log (M:ℝ)/13)*(U:ℝ) ≤ T ∧
      Real.exp (4200*Real.log (U:ℝ)) ≤ (M:ℝ)/(h*d:ℕ) := by
  let L := Real.log (M:ℝ)
  let N := (M:ℝ)/h
  let B := Real.exp x
  have mr : (1:ℝ) < M := by exact_mod_cast mp
  have hr : (0:ℝ) < h := by exact_mod_cast hp
  have ur : (0:ℝ) < U := by exact_mod_cast up
  have pr : (0:ℝ) < p := by exact_mod_cast pp
  have pdr : (p:ℝ) ≤ d := by exact_mod_cast pd
  have dr : (0:ℝ) < d := pr.trans_le pdr
  have mp' : (0:ℝ) < M := lt_trans zero_lt_one mr
  have np : 0 < N := by dsimp [N]; positivity
  have Lp : 0 < L := Real.log_pos mr
  have hs' : (h:ℝ)^2 ≤ (M:ℝ) := by exact_mod_cast hs
  have hl := Real.log_le_log (show 0 < (h:ℝ)^2 by positivity) hs'
  rw [Real.log_pow] at hl
  push_cast at hl
  have nl : L/2 ≤ Real.log N := by
    dsimp [N]
    rw [Real.log_div mp'.ne' hr.ne']
    change 2*Real.log (h:ℝ) ≤ L at hl
    linarith only [hl]
  have dl := Real.log_le_log (show 0 < (d:ℝ)^3 by positivity) dc
  change Real.log ((d:ℝ)^3) ≤ Real.log (N^2) at dl
  rw [Real.log_pow,Real.log_pow] at dl
  push_cast at dl
  have pl := Real.log_le_log pr pdr
  have eqT : T^2 = N/(p:ℝ) := by
    rw [sqT]
    dsimp [N]
    push_cast
    rw [div_div]
  have tl : 2*Real.log T = Real.log N-Real.log (p:ℝ) := by
    have eq := congrArg Real.log eqT
    rw [Real.log_pow,Real.log_div np.ne' pr.ne'] at eq
    exact_mod_cast eq
  have tbound : L/12 ≤ Real.log T := by linarith only [nl,dl,pl,tl]
  have qbound : L/6 ≤ Real.log (N/(d:ℝ)) := by
    rw [Real.log_div np.ne' dr.ne']
    linarith only [nl,dl]
  have B32 : 32 ≤ B := by
    dsimp [B]
    linarith only [x31,Real.add_one_le_exp x]
  have Bbig : 25200 ≤ B^3 := by
    have hh := pow_le_pow_left₀ (by norm_num : 0 ≤ (32:ℝ)) B32 3
    norm_num at hh
    linarith only [hh]
  have small : L/B^3 ≤ L/25200 :=
    div_le_div_of_nonneg_left Lp.le (by norm_num) Bbig
  have ul : Real.log (U:ℝ) ≤ L/B^3 := by
    calc
      _ ≤ Real.log (Real.exp (L/B^3)) := Real.log_le_log ur upper
      _ = _ := Real.log_exp _
  have eqH : (M:ℝ)/(h*d:ℕ) = N/(d:ℝ) := by
    dsimp [N]
    push_cast
    rw [div_div]
  constructor
  · change Real.exp (L/13)*(U:ℝ) ≤ T
    rw [← Real.exp_log ur,← Real.exp_add,← Real.exp_log tp]
    exact Real.exp_le_exp.mpr (by linarith only [tbound,ul,small,Lp])
  · rw [eqH]
    calc
      _ ≤ Real.exp (L/6) := Real.exp_le_exp.mpr (by linarith only [ul,small])
      _ ≤ _ := by
        rw [← Real.exp_log (div_pos np dr)]
        exact Real.exp_le_exp.mpr qbound

/-- §6: instantiate both integer cofactor cutoffs with the actual long quotient,
including the logarithmic denominator and exponentially small floor error. -/
theorem slow_low_rank_integer_cutoffs (L H : ℝ) (r : ℕ)
    (rp : 0 < r) (room : 2 ≤ L/(12*(r:ℝ)))
    (length : Real.exp (L/6) ≤ H) :
    let B := ⌊Real.exp (L/12)⌋₊
    let Z := ⌊Real.exp (L/(12*(r:ℝ)))⌋₊
    1 < Z ∧ Z^r ≤ B ∧ L/(24*(r:ℝ)) ≤ Real.log (Z:ℝ) ∧
      (B:ℝ) ≤ Real.exp (-L/12)*H := by
  intro B Z
  let a := L/(12*(r:ℝ))
  have rr : 0 < (r:ℝ) := by exact_mod_cast rp
  have ha : 2 ≤ a := room
  have ae : Real.exp a = Real.exp (a/2)*Real.exp (a/2) := by
    rw [← Real.exp_add,show a/2+a/2=a by ring]
  have e2 : 2 ≤ Real.exp (a/2) := by
    linarith only [Real.add_one_le_exp (a/2),ha]
  have e3 : 3 ≤ Real.exp a := by
    linarith only [Real.add_one_le_exp a,ha]
  have Z2 : 2 ≤ Z := by
    dsimp [Z]
    apply Nat.le_floor
    change (2:ℝ) ≤ Real.exp a
    linarith only [e3]
  have Zp : 0 < (Z:ℝ) := by exact_mod_cast (show 0 < Z by omega)
  have Zlo : Real.exp (a/2) ≤ (Z:ℝ) := by
    have hh : Real.exp a < (Z:ℝ)+1 := Nat.lt_floor_add_one _
    have hprod := mul_le_mul_of_nonneg_right e2 (Real.exp_pos (a/2)).le
    nlinarith only [hh,ae,hprod,e2]
  have Zhi : (Z:ℝ) ≤ Real.exp a := Nat.floor_le (Real.exp_pos _).le
  have ar : (r:ℝ)*a = L/12 := by
    dsimp [a]
    field_simp [rr.ne'] <;> ring
  have powZ : Z^r ≤ B := by
    dsimp [B]
    apply Nat.le_floor
    push_cast
    calc
      (Z:ℝ)^r ≤ (Real.exp a)^r := pow_le_pow_left₀ Zp.le Zhi r
      _ = Real.exp ((r:ℝ)*a) := by rw [← Real.exp_nat_mul]
      _ = _ := by rw [ar]
  have logZ : a/2 ≤ Real.log (Z:ℝ) := by
    have hh := Real.log_le_log (Real.exp_pos (a/2)) Zlo
    simpa only [Real.log_exp] using hh
  refine ⟨by omega,powZ,?_,?_⟩
  · convert logZ using 1 <;> dsimp [a] <;> ring
  · calc
      (B:ℝ) ≤ Real.exp (L/12) := Nat.floor_le (Real.exp_pos _).le
      _ = Real.exp (-L/12)*Real.exp (L/6) := by
        rw [← Real.exp_add]
        congr 1 <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left length (Real.exp_pos _).le

/-- §6: cubic anchor size and the retained smooth-part bound imply the long quotient required for integer cofactor cutoffs. -/
theorem slow_low_rank_cube_quotient
    (M h d : ℕ) (mp : 1 < M) (hp : 0 < h) (dp : 0 < d)
    (hs : h^2 ≤ M) (dc : (d:ℝ)^3 ≤ ((M:ℝ)/h)^2) :
    Real.exp (Real.log (M:ℝ)/6) ≤ (M:ℝ)/(h*d:ℕ) := by
  let L := Real.log (M:ℝ)
  let N := (M:ℝ)/h
  have mr : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have hr : (0:ℝ) < h := by exact_mod_cast hp
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  have np : 0 < N := by dsimp [N]; positivity
  have hs' : (h:ℝ)^2 ≤ (M:ℝ) := by exact_mod_cast hs
  have hl := Real.log_le_log (show 0 < (h:ℝ)^2 by positivity) hs'
  rw [Real.log_pow] at hl
  push_cast at hl
  have nl : L/2 ≤ Real.log N := by
    dsimp [N]
    rw [Real.log_div mr.ne' hr.ne']
    change 2*Real.log (h:ℝ) ≤ L at hl
    linarith only [hl]
  have dl := Real.log_le_log (show 0 < (d:ℝ)^3 by positivity) dc
  change Real.log ((d:ℝ)^3) ≤ Real.log (N^2) at dl
  rw [Real.log_pow,Real.log_pow] at dl
  push_cast at dl
  have qbound : L/6 ≤ Real.log (N/(d:ℝ)) := by
    rw [Real.log_div np.ne' dr.ne']
    linarith only [nl,dl]
  have eqH : (M:ℝ)/(h*d:ℕ) = N/(d:ℝ) := by
    dsimp [N]
    push_cast
    rw [div_div]
  rw [eqH,← Real.exp_log (div_pos np dr)]
  exact Real.exp_le_exp.mpr qbound

/-- §6: explicit Mertens-normalized cofactor error and ordered-bank second-moment envelope. -/
theorem slow_low_rank_error_envelope
    (B L V Z μP μQ C D : ℝ) (R r : ℕ)
    (b1 : 1 ≤ B) (lp : 0 < L) (vp : 0 < V)
    (zp : 0 < Real.log Z) (mp : 0 ≤ μP) (mq : 0 ≤ μQ)
    (cp : 0 ≤ C) (dp : 0 ≤ D) (rp : 0 < R) (rr : 0 < r)
    (mertens : 1/V ≤ D*L/B^3)
    (logZ : L/(24*(r:ℝ)) ≤ Real.log Z) :
    let K := 14/(L/(26*(R:ℝ)))*Real.exp μP
    let J := C*(2:ℝ)^R*Real.exp μP+288*K*(1+1/Real.log 2)/V
    let η := (Real.exp (-L/12)+(1+μQ)^r*Real.log 4/Real.log Z*Real.exp 1)/V
    J ≤ Real.exp μP*(C*(2:ℝ)^R+288*(1+1/Real.log 2)*364*(R:ℝ)*D) ∧
    η ≤ D*(12+24*(r:ℝ)*(1+μQ)^r*Real.log 4*Real.exp 1)/B^3 := by
  intro K J η
  have bp : 0 < B := by linarith
  have rR : 0 < (R:ℝ) := by exact_mod_cast rp
  have rrR : 0 < (r:ℝ) := by exact_mod_cast rr
  have log2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have log4p : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have b3 : 1 ≤ B^3 := one_le_pow₀ b1
  have lZ : L/Real.log Z ≤ 24*(r:ℝ) := by
    have hh := (div_le_iff₀ (show 0 < 24*(r:ℝ) by positivity)).mp logZ
    exact (div_le_iff₀ zp).mpr (by simpa only [mul_comm] using hh)
  have lBeta : L*Real.exp (-L/12) ≤ 12 := by
    rw [show -L/12= -(L/12) by ring,Real.exp_neg,← div_eq_mul_inv]
    apply (div_le_iff₀ (Real.exp_pos _)).mpr
    linarith only [Real.add_one_le_exp (L/12)]
  have kV : K/V ≤ 364*(R:ℝ)*Real.exp μP*D := by
    calc
      _ = (364*(R:ℝ)*Real.exp μP/L)*(1/V) := by
        dsimp [K]
        field_simp [lp.ne',vp.ne',rR.ne'] <;> ring
      _ ≤ (364*(R:ℝ)*Real.exp μP/L)*(D*L/B^3) :=
        mul_le_mul_of_nonneg_left mertens (by positivity)
      _ = (364*(R:ℝ)*Real.exp μP*D)/B^3 := by
        field_simp [lp.ne'] <;> ring
      _ ≤ _ := div_le_self (by positivity) b3
  constructor
  · calc
      J = C*(2:ℝ)^R*Real.exp μP+288*(1+1/Real.log 2)*(K/V) := by dsimp [J]; ring
      _ ≤ C*(2:ℝ)^R*Real.exp μP+
          288*(1+1/Real.log 2)*(364*(R:ℝ)*Real.exp μP*D) :=
        add_le_add_left (mul_le_mul_of_nonneg_left kV (by positivity)) _
      _ = _ := by ring
  · let W := (1+μQ)^r*Real.log 4*Real.exp 1
    have wn : 0 ≤ W := by dsimp [W]; positivity
    calc
      η = (Real.exp (-L/12)+W/Real.log Z)*(1/V) := by dsimp [η,W]; ring
      _ ≤ (Real.exp (-L/12)+W/Real.log Z)*(D*L/B^3) :=
        mul_le_mul_of_nonneg_left mertens (by positivity)
      _ = D*(L*Real.exp (-L/12)+(L/Real.log Z)*W)/B^3 := by ring
      _ ≤ D*(12+(24*(r:ℝ))*W)/B^3 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (add_le_add lBeta (mul_le_mul_of_nonneg_right lZ wn)) dp) (by positivity)
      _ = _ := by dsimp [W]; ring

/-- §6: every fixed polynomially weighted actual low-rank source error vanishes, uniformly in the logarithmic ambient length. -/
set_option maxHeartbeats 3000000 in
theorem slow_eventual_low_rank_error
    (A C D ε : ℝ) (m : ℕ) (a1 : 1 ≤ A) (cp : 0 ≤ C) (dp : 0 < D) (ep : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ (L V Z μP μQ : ℝ) (R r : ℕ),
      0 < L → 0 < V → 0 < Real.log Z → 0 ≤ μP → 0 ≤ μQ →
      0 < R → 0 < r → (R:ℝ) ≤ A*Real.log x → (r:ℝ) ≤ A*Real.log x →
      μP ≤ A*Real.log x → μQ ≤ A*x →
      1/V ≤ D*L/(Real.exp x)^3 →
      L/(24*(r:ℝ)) ≤ Real.log Z →
      let K := 14/(L/(26*(R:ℝ)))*Real.exp μP
      let J := C*(2:ℝ)^R*Real.exp μP+288*K*(1+1/Real.log 2)/V
      let η := (Real.exp (-L/12)+(1+μQ)^r*Real.log 4/Real.log Z*Real.exp 1)/V
      x^m*J*η ≤ ε := by
  let k := 288*(1+1/Real.log 2)*364*D
  let K₁ := C+k*A+1
  let K₂ := D*(12+24*A*Real.log 4*Real.exp 1)+1
  have log2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have log4p : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have ap : 0 < A := by linarith
  have kn : 0 ≤ k := by dsimp [k]; positivity
  have k₁p : 0 < K₁ := by dsimp [K₁]; positivity
  have k₂p : 0 < K₂ := by dsimp [K₂]; positivity
  have small := slow_eventual_log_square_error (4*(A+1)^2) m (ε/(K₁*K₂))
    (by positivity) (by positivity)
  filter_upwards [small,Filter.eventually_ge_atTop (Real.exp 1)] with x hx xbig
  intro L V Z μP μQ R r lp vp zp mp mq rp rr Rb rb mub muq mertens logZ K J η
  let l := Real.log x
  let E := Real.exp ((A+1)^2*l^2)
  let B := Real.exp x
  have xp : 0 < x := (Real.exp_pos _).trans_le xbig
  have x1 : 1 ≤ x := by linarith only [xbig,Real.add_one_le_exp (1:ℝ)]
  have l1 : 1 ≤ l := by
    have h := Real.log_le_log (Real.exp_pos 1) xbig
    simpa only [Real.log_exp,l] using h
  have l2 : l ≤ l^2 := by nlinarith only [mul_nonneg (show 0 ≤ l-1 by linarith) (show 0 ≤ l by linarith)]
  have ec : 1 ≤ (A+1)^2 := by nlinarith only [sq_nonneg A,a1]
  have e1 : 1 ≤ E := by dsimp [E]; exact Real.one_le_exp (by positivity)
  have leE : l ≤ E := by
    calc
      l ≤ l^2 := l2
      _ ≤ (A+1)^2*l^2 := le_mul_of_one_le_left (sq_nonneg _) ec
      _ ≤ E := by dsimp [E]; linarith only [Real.add_one_le_exp ((A+1)^2*l^2)]
  have al : A*l ≤ (A+1)^2*l^2 := by
    calc
      _ ≤ A*l^2 := mul_le_mul_of_nonneg_left l2 ap.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [sq_nonneg A,a1]) (sq_nonneg _)
  have Rle : (R:ℝ) ≤ A*E := Rb.trans (mul_le_mul_of_nonneg_left leE ap.le)
  have rle : (r:ℝ) ≤ A*E := rb.trans (mul_le_mul_of_nonneg_left leE ap.le)
  have expP : Real.exp μP ≤ E := Real.exp_le_exp.mpr (mub.trans al)
  have twoR : (2:ℝ)^R ≤ E := by
    calc
      _ ≤ (Real.exp 1)^R := pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)]) R
      _ = Real.exp (R:ℝ) := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ E := Real.exp_le_exp.mpr (Rb.trans al)
  have qbound : 1+μQ ≤ Real.exp ((A+1)*l) := by
    calc
      _ ≤ (A+1)*x := by nlinarith only [muq,x1]
      _ ≤ Real.exp A*x := mul_le_mul_of_nonneg_right
        (by linarith only [Real.add_one_le_exp A]) xp.le
      _ = Real.exp (A+l) := by rw [Real.exp_add]; dsimp [l]; rw [Real.exp_log xp]
      _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg ap.le (show 0 ≤ l-1 by linarith)])
  have powQ : (1+μQ)^r ≤ E := by
    calc
      _ ≤ (Real.exp ((A+1)*l))^r := pow_le_pow_left₀ (by linarith) qbound r
      _ = Real.exp ((r:ℝ)*((A+1)*l)) := by rw [← Real.exp_nat_mul]
      _ ≤ E := by
        apply Real.exp_le_exp.mpr
        calc
          _ ≤ (A*l)*((A+1)*l) := mul_le_mul_of_nonneg_right rb (by positivity)
          _ = A*(A+1)*l^2 := by ring
          _ ≤ (A+1)^2*l^2 := mul_le_mul_of_nonneg_right (by nlinarith only [a1]) (sq_nonneg _)
  have B1 : 1 ≤ B := by dsimp [B]; exact Real.one_le_exp xp.le
  have env := slow_low_rank_error_envelope B L V Z μP μQ C D R r B1 lp vp zp mp mq cp dp.le rp rr mertens logZ
  have jn : 0 ≤ J := by dsimp [J,K]; positivity
  have en : 0 ≤ η := by dsimp [η]; positivity
  have jBound : J ≤ K₁*E^2 := by
    calc
      _ ≤ Real.exp μP*(C*(2:ℝ)^R+k*(R:ℝ)) := by
        convert env.1 using 1 <;> dsimp [k] <;> ring
      _ ≤ E*(C*E+k*(A*E)) :=
        mul_le_mul expP (add_le_add (mul_le_mul_of_nonneg_left twoR cp)
          (mul_le_mul_of_nonneg_left Rle kn)) (by positivity) (by positivity)
      _ = (C+k*A)*E^2 := by ring
      _ ≤ K₁*E^2 := mul_le_mul_of_nonneg_right (by dsimp [K₁]; linarith) (sq_nonneg _)
  have etaBound : η ≤ K₂*E^2/B^3 := by
    have term : (r:ℝ)*(1+μQ)^r ≤ A*E^2 := by
      calc
        _ ≤ (A*E)*E := mul_le_mul rle powQ (by positivity) (by positivity)
        _ = _ := by ring
    have t : 24*(r:ℝ)*(1+μQ)^r*Real.log 4*Real.exp 1 ≤
        (24*A*Real.log 4*Real.exp 1)*E^2 := by
      have hh := mul_le_mul_of_nonneg_left term (show 0 ≤ 24*Real.log 4*Real.exp 1 by positivity)
      convert hh using 1 <;> ring
    have const : (12:ℝ) ≤ 12*E^2 := by
      exact (le_mul_iff_one_le_right (by norm_num : (0:ℝ)<12)).mpr (one_le_pow₀ e1)
    calc
      _ ≤ D*(12+24*(r:ℝ)*(1+μQ)^r*Real.log 4*Real.exp 1)/B^3 := env.2
      _ ≤ D*(12*E^2+(24*A*Real.log 4*Real.exp 1)*E^2)/B^3 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add const t) dp.le) (by positivity)
      _ = (D*(12+24*A*Real.log 4*Real.exp 1))*E^2/B^3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by dsimp [K₂]; linarith) (sq_nonneg _)) (by positivity)
  have prodBound : J*η ≤ K₁*K₂*E^4/B^3 := by
    calc
      _ ≤ (K₁*E^2)*(K₂*E^2/B^3) := mul_le_mul jBound etaBound en (by positivity)
      _ = _ := by ring
  have Bcube : B ≤ B^3 := by
    calc
      B = B^1 := by ring
      _ ≤ B^3 := pow_le_pow_right₀ B1 (by norm_num)
  have efour : E^4 = Real.exp (4*(A+1)^2*(Real.log x)^2) := by
    dsimp [E,l]
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  calc
    x^m*J*η = x^m*(J*η) := by ring
    _ ≤ x^m*(K₁*K₂*E^4/B^3) := mul_le_mul_of_nonneg_left prodBound (by positivity)
    _ = K₁*K₂*(E^4*x^m/B^3) := by ring
    _ ≤ K₁*K₂*(E^4*x^m/B) := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) Bcube) (by positivity)
    _ = K₁*K₂*(Real.exp (4*(A+1)^2*(Real.log x)^2)*x^m/Real.exp x) := by rw [efour]; rfl
    _ ≤ K₁*K₂*(ε/(K₁*K₂)) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = ε := by field_simp [k₁p.ne',k₂p.ne']

/-- §§7–8: polynomially weighted rare-source charges and boundary relative errors vanish with the actual reciprocal-mass budget. -/
theorem slow_eventual_rare_boundary_error
    (A C D ε : ℝ) (m : ℕ) (an : 0 ≤ A) (cn : 0 ≤ C) (dn : 0 ≤ D) (ep : 0 < ε) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ (L μ : ℝ) (R : ℕ), 0 < L →
      Real.exp x-1 ≤ 2*Real.log L → (R:ℝ) ≤ A*Real.log x → μ ≤ A*Real.log x →
      let B := Real.exp x
      let t := B-1
      let κ := 1/x^2
      let k := ⌈2*x^2⌉₊
      let P₀ := Real.exp (L*κ/4)
      let lam := 1/B
      let a := Real.exp (-t/(4*(k:ℝ)))
      let η := 2*a+(⌊1/κ^2⌋₊+1 : ℕ)*(lam+1/P₀)
      x^m*(C*(2:ℝ)^R*Real.exp μ*η) ≤ ε ∧
      x^m*(5*Real.exp (9/10)*Real.exp (-90*x)+72*D*η) ≤ ε := by
  let n := ⌈2*A⌉₊
  let K := 1+C+5*Real.exp (9/10)+72*D
  have kp : 0 < K := by dsimp [K]; positivity
  have nA : 2*A ≤ (n:ℝ) := Nat.le_ceil _
  have small := slow_eventual_weighted_rare_errors (m+n) (ε/K) (by positivity)
  filter_upwards [small,Filter.eventually_ge_atTop (Real.exp 1)] with x hx xbig
  intro L μ R lp range Rb mb B t κ k P₀ lam a η
  have xp : 0 < x := (Real.exp_pos _).trans_le xbig
  have x1 : 1 ≤ x := by linarith only [xbig,Real.add_one_le_exp (1:ℝ)]
  have l1 : 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos 1) xbig
    simpa only [Real.log_exp] using h
  have h := hx L lp range
  change x^(m+n)*η ≤ ε/K ∧ x^(m+n)*Real.exp (-90*x) ≤ ε/K ∧ _ at h
  have en : 0 ≤ η := by dsimp [η,lam,B,a,P₀]; positivity
  have gain : (2:ℝ)^R*Real.exp μ ≤ x^n := by
    calc
      _ ≤ (Real.exp 1)^R*Real.exp μ :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)]) R)
          (Real.exp_pos _).le
      _ = Real.exp ((R:ℝ)+μ) := by rw [← Real.exp_nat_mul,mul_one,← Real.exp_add]
      _ ≤ Real.exp ((n:ℝ)*Real.log x) := by
        apply Real.exp_le_exp.mpr
        exact (show (R:ℝ)+μ ≤ (2*A)*Real.log x by linarith only [Rb,mb]).trans
          (mul_le_mul_of_nonneg_right nA (by linarith))
      _ = x^n := by rw [Real.exp_nat_mul,Real.exp_log xp]
  have xpow : x^m ≤ x^(m+n) := pow_le_pow_right₀ x1 (by omega)
  have rare : x^m*η ≤ ε/K := (mul_le_mul_of_nonneg_right xpow en).trans h.1
  have sieve : x^m*Real.exp (-90*x) ≤ ε/K :=
    (mul_le_mul_of_nonneg_right xpow (Real.exp_pos _).le).trans h.2.1
  have Kc : C ≤ K := by dsimp [K]; linarith only [Real.exp_pos (9/10:ℝ),dn]
  have Kd : 5*Real.exp (9/10)+72*D ≤ K := by dsimp [K]; linarith only [cn]
  have epsn : 0 ≤ ε/K := by positivity
  constructor
  · calc
      _ = C*(x^m*((2:ℝ)^R*Real.exp μ)*η) := by ring
      _ ≤ C*(x^m*x^n*η) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left gain (by positivity)) en) cn
      _ = C*(x^(m+n)*η) := by rw [pow_add]
      _ ≤ C*(ε/K) := mul_le_mul_of_nonneg_left h.1 cn
      _ ≤ K*(ε/K) := mul_le_mul_of_nonneg_right Kc epsn
      _ = ε := by field_simp [kp.ne']
  · calc
      _ = (5*Real.exp (9/10))*(x^m*Real.exp (-90*x))+72*D*(x^m*η) := by ring
      _ ≤ (5*Real.exp (9/10))*(ε/K)+72*D*(ε/K) :=
        add_le_add (mul_le_mul_of_nonneg_left sieve (by positivity))
          (mul_le_mul_of_nonneg_left rare (by positivity))
      _ = (5*Real.exp (9/10)+72*D)*(ε/K) := by ring
      _ ≤ K*(ε/K) := mul_le_mul_of_nonneg_right Kd epsn
      _ = ε := by field_simp [kp.ne']
end
end Erdos708
