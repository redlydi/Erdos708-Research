import Erdos708.PrimeLog
import Erdos708.DenseGap

namespace Erdos708
open Finset Real Filter

private theorem floor_exp_bounds (a : ℝ) (ha : 0 ≤ a) :
    0 < ⌊exp a⌋₊ ∧ a - log 2 ≤ log (⌊exp a⌋₊:ℝ) ∧ log (⌊exp a⌋₊:ℝ) ≤ a := by
  have p : 1 ≤ ⌊exp a⌋₊ := Nat.le_floor (by simpa using one_le_exp_iff.mpr ha)
  have r : (1:ℝ) ≤ ⌊exp a⌋₊ := by exact_mod_cast p
  refine ⟨p,?_,?_⟩
  · have b := log_le_log (exp_pos a)
      (show exp a ≤ 2*⌊exp a⌋₊ by linarith [Nat.lt_floor_add_one (exp a)])
    rw [log_exp,log_mul (by norm_num) (by linarith)] at b
    linarith
  · simpa using log_le_log (zero_lt_one.trans_le r) (Nat.floor_le (exp_pos a).le)

private theorem prime_strip (P : Finset ℕ) (a b : ℝ) (ha : 0 < a) (ab : a ≤ b)
    (band : ∀ p ∈ P, p.Prime ∧ a < log p ∧ log p ≤ b) :
    a*reciprocalMass P ≤ b-a+(3+log 2+log 4) := by
  let L := ⌊exp a⌋₊
  let U := ⌊exp b⌋₊
  obtain ⟨lp,lo,_⟩ := floor_exp_bounds a ha.le
  obtain ⟨up,_,hi⟩ := floor_exp_bounds b (ha.le.trans ab)
  have inside (p : ℕ) (hp : p ∈ primesTo L) : log p ≤ a := by
    have pp := (mem_filter.mp hp).2
    have le : p ≤ L := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    exact (log_le_log (by exact_mod_cast pp.pos : (0:ℝ)<p) (Nat.cast_le.mpr le)).trans
      (floor_exp_bounds a ha.le).2.2
  have dis : Disjoint (primesTo L) P :=
    disjoint_left.mpr fun p hl hp => (not_lt_of_ge (inside p hl)) (band p hp).2.1
  have sub : primesTo L ∪ P ⊆ primesTo U := by
    intro p hp
    have h : p.Prime ∧ log p ≤ b := by
      rcases mem_union.mp hp with hl|h
      · exact ⟨(mem_filter.mp hl).2,(inside p hl).trans ab⟩
      · exact ⟨(band p h).1,(band p h).2.2⟩
    have ub := (log_le_iff_le_exp (by exact_mod_cast h.1.pos : (0:ℝ) < p)).mp h.2
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ub)),h.1⟩
  have sum : (∑ p ∈ primesTo L ∪ P, log p / p) ≤ primeLogSum U :=
    sum_le_sum_of_subset_of_nonneg sub fun p _ _ => div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
  rw [sum_union dis] at sum
  have bd : a*reciprocalMass P ≤ ∑ p ∈ P, log p / p := by
    simp only [reciprocalMass,mul_sum,← mul_div_assoc,mul_one]
    exact sum_le_sum fun p hp => div_le_div_of_nonneg_right (band p hp).2.1.le (Nat.cast_nonneg _)
  have l := (prime_log_estimate L lp).1
  have u := (prime_log_estimate U up).2
  change primeLogSum L + _ ≤ _ at sum
  change a-log 2 ≤ log L at lo
  change log U ≤ b at hi
  linarith only [l,u,bd,sum,lo,hi]

/-- Geometric partition on the logarithmic scale. Each strip costs at most
0.124 once the additive errors are at most 0.001 times the first endpoint. -/
private theorem log_strips (k : ℕ) (P : Finset ℕ) (a : ℝ) (ha : 0 < a)
    (big : 1000*(3+log 2+log 4) ≤ a)
    (band : ∀ p ∈ P, p.Prime ∧ a < log p ∧ log p ≤ a*(1123/1000)^k) :
    reciprocalMass P ≤ (k:ℝ)*(124/1000) := by
  induction k generalizing P with
  | zero =>
    have e : P = ∅ := eq_empty_iff_forall_not_mem.mpr fun p hp => by
      have h := band p hp
      simp at h
      exact (not_lt_of_ge h.2.2) h.2.1
    simp [e,reciprocalMass]
  | succ k ih =>
    let b := a*(1123/1000)^k
    have ab : a ≤ b := le_mul_of_one_le_right ha.le (one_le_pow₀ (by norm_num))
    let Q := P.filter (fun p : ℕ => log p ≤ b)
    let R := P.filter (fun p : ℕ => ¬log p ≤ b)
    have q : reciprocalMass Q ≤ (k:ℝ)*(124/1000) := by
      apply ih
      intro p hp
      obtain ⟨h,u⟩ := mem_filter.mp hp
      exact ⟨(band p h).1,(band p h).2.1,u⟩
    have bp := ha.trans_le ab
    have r := prime_strip R b (b*(1123/1000)) bp (by linarith) (by
      intro p hp
      obtain ⟨h,u⟩ := mem_filter.mp hp
      exact ⟨(band p h).1,lt_of_not_ge u,by simpa only [b,pow_succ,← mul_assoc] using
        (band p h).2.2⟩)
    have cost : reciprocalMass R ≤ 124/1000 := by
      apply le_of_mul_le_mul_left _ bp
      linarith only [r,big,ab]
    have eq : reciprocalMass Q + reciprocalMass R = reciprocalMass P :=
      sum_filter_add_sum_filter_not P (fun p : ℕ => log p ≤ b) (fun p => (1:ℝ)/p)
    rw [← eq,Nat.cast_succ]
    linarith

theorem prime_middle_band :
    ∀ᶠ M : ℕ in atTop, ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p^2 ≤ M ∧ M < p^5) → reciprocalMass P ≤ 992/1000 := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (5000*(3+log 2+log 4))),eventually_gt_atTop 1] with M big hm
  intro P band
  change 5000*(3+log 2+log 4) ≤ log M at big
  have mr : (1:ℝ) < M := by exact_mod_cast hm
  have lp := log_pos mr
  have est := log_strips 8 P (log M/5) (by positivity) (by linarith) (by
    intro p hp
    obtain ⟨prime,u,l⟩ := band p hp
    have pos : (0:ℝ) < p := by exact_mod_cast prime.pos
    have lo := log_lt_log (zero_lt_one.trans mr) (by exact_mod_cast l : (M:ℝ) < (p:ℝ)^5)
    have hi := log_le_log (pow_pos pos 2) (by exact_mod_cast u : (p:ℝ)^2 ≤ (M:ℝ))
    rw [log_pow,Nat.cast_ofNat] at lo hi
    refine ⟨prime,?_,?_⟩ <;> linarith)
  norm_num at est ⊢
  exact est

private theorem higher_layers (M p : ℕ) (hm : 1 ≤ M) (pp : p.Prime) :
    (∑ j ∈ Ico 2 (M+1), log ((p:ℝ)^j) / (p:ℝ)^j) ≤
      6 * (log p / ((p:ℝ)*(p-1))) := by
  have pr : (2:ℝ) ≤ p := by exact_mod_cast pp.two_le
  have pos : (0:ℝ) < p := by linarith
  let F := fun j : ℕ => (2*(j:ℝ)+2)/(p:ℝ)^j
  have step (j : ℕ) (_ : j ∈ Ico 2 (M+1)) :
      (j:ℝ)/(p:ℝ)^j ≤ -F (j+1) - -F j := by
    dsimp [F]
    rw [pow_succ,Nat.cast_add,Nat.cast_one,neg_sub_neg]
    have h : (2*((j:ℝ)+1)+2)/(p:ℝ) ≤ (j:ℝ)+2 := by
      apply (div_le_iff₀ pos).mpr
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    rw [mul_comm ((p:ℝ)^j),← div_div]
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have sum := sum_le_sum step
  rw [sum_Ico_sub (fun j => -F j) (by omega),neg_sub_neg] at sum
  have e : F 2 = 6/((p:ℝ)^2) := by norm_num [F]
  have le : 6/((p:ℝ)^2) ≤ 6/((p:ℝ)*(p-1)) :=
    div_le_div_of_nonneg_left (by norm_num) (mul_pos pos (by linarith)) (by nlinarith)
  have bd := sum.trans ((sub_le_self _ (by dsimp [F]; positivity)).trans (e.le.trans le))
  simp only [Real.log_pow,mul_div_right_comm,← sum_mul]
  refine (mul_le_mul_of_nonneg_right bd (log_natCast_nonneg p)).trans_eq ?_
  ring

theorem higher_power_log_bound (M : ℕ) (hm : 1 ≤ M) (Q : Finset ℕ)
    (powers : ∀ q ∈ Q, ∃ p j : ℕ, p.Prime ∧ 2 ≤ j ∧ q = p^j ∧ q ≤ M) :
    (∑ q ∈ Q, log q / q) ≤ 12 := by
  let P := primesTo M
  let J := Ico 2 (M+1)
  let g := fun z : ℕ × ℕ => z.1^z.2
  let f := fun q : ℕ => log q / q
  have sub : Q ⊆ (P ×ˢ J).image g := by
    intro q hq
    obtain ⟨p,j,pp,jp,rfl,cap⟩ := powers q hq
    have pl : p ≤ M := (Nat.le_pow (by omega : 0 < j)).trans cap
    have jl : j < M := (Nat.lt_pow_self pp.one_lt).trans_le cap
    exact mem_image.mpr ⟨(p,j),mem_product.mpr
      ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le pl),pp⟩,
       mem_Ico.mpr ⟨jp,by simpa using Nat.lt_succ_of_le jl.le⟩⟩,rfl⟩
  have fn (q : ℕ) : 0 ≤ f q := div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
  have u : Q.sum f ≤ ∑ z ∈ P ×ˢ J, f (g z) :=
    (sum_le_sum_of_subset_of_nonneg sub (fun q _ _ => fn q)).trans
      (sum_image_le_of_nonneg (fun q _ => fn q))
  rw [sum_product] at u
  simp only [g,f,Nat.cast_pow] at u
  have v := sum_le_sum (fun p (hp : p ∈ P) => higher_layers M p hm (mem_filter.mp hp).2)
  rw [← mul_sum] at v
  exact (u.trans v).trans ((mul_le_mul_of_nonneg_left (prime_log_tail M)
    (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by norm_num))

/-- The two middle-band contributions are bounded separately. For
non-prime powers the logarithmic moment is bounded uniformly in M. -/
theorem prime_power_middle_band : PrimePowerMiddleBand := by
  refine ⟨996/1000,by norm_num,?_⟩
  filter_upwards [prime_middle_band,eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 15000)] with M band mp big
  intro Q hq
  let P := Q.filter Nat.Prime
  let H := Q.filter (fun q => ¬q.Prime)
  have pbd : reciprocalMass P ≤ 992/1000 := band _ fun p hp =>
    ⟨(mem_filter.mp hp).2,(hq p (mem_filter.mp hp).1).2⟩
  have power (q : ℕ) (h : q ∈ H) : ∃ p j : ℕ, p.Prime ∧ 2 ≤ j ∧ q = p^j ∧ q ≤ M := by
    obtain ⟨hq',np⟩ := mem_filter.mp h
    obtain ⟨⟨p,j,pp,hj,e⟩,sqle,_⟩ := hq q hq'
    have ne : j ≠ 1 := by
      intro one
      rw [one,pow_one] at e
      exact np (e.symm ▸ pp)
    exact ⟨p,j,pp,by omega,e,(Nat.le_pow (by decide : 0 < 2)).trans sqle⟩
  have high := higher_power_log_bound M mp.le H power
  change (15000:ℝ) ≤ log M at big
  have low : 3000*reciprocalMass H ≤ ∑ q ∈ H, log q / q := by
    simp only [reciprocalMass,mul_sum,← mul_div_assoc,mul_one]
    apply sum_le_sum
    intro q h
    have l := log_lt_log (by exact_mod_cast (zero_lt_one.trans mp) : (0:ℝ) < M)
      (show (M:ℝ) < (q:ℝ)^5 by exact_mod_cast (hq q (mem_filter.mp h).1).2.2)
    rw [log_pow,Nat.cast_ofNat] at l
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have eq : reciprocalMass P + reciprocalMass H = reciprocalMass Q :=
    sum_filter_add_sum_filter_not Q Nat.Prime (fun q => (1:ℝ)/q)
  linarith only [eq,pbd,high,low]

/-- The strict dense theorem, uniform over shifts. -/
theorem strict_dense_extension :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ),
      N ≤ A.card → (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (M:ℝ) ≤ (2+c)*A.card → H M A (window s M) ≤ 2*A.card := by
  exact strict_dense_of_band prime_power_middle_band


/-- Reciprocal mass in a moving logarithmic band for the two-stage sieve. -/
theorem sieve_band_mass (P : Finset ℕ) (a T : ℝ) (ha : 10000 ≤ a) (ht : 1 ≤ T)
    (band : ∀ p ∈ P, p.Prime ∧ a < log p ∧ log p ≤ a*exp (2*T)) :
    reciprocalMass P ≤ 3*T := by
  let k := ⌈20*T⌉₊
  have kl : 20*T ≤ k := Nat.le_ceil _
  have ku : (k:ℝ) < 20*T+1 := Nat.ceil_lt_add_one (by linarith)
  have l := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (1123/1000)⁻¹)
  rw [log_inv] at l
  have scale : exp (2*T) ≤ (1123/1000:ℝ)^k := by
    rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
    linarith [mul_le_mul_of_nonneg_left (show 1/10 ≤ log (1123/1000) by linarith)
      (Nat.cast_nonneg (α := ℝ) k)]
  have big : 1000*(3+log 2+log 4) ≤ a := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  refine (log_strips k P a (by linarith) big ?_).trans (by linarith)
  exact fun p h => ⟨(band p h).1,(band p h).2.1,
    (band p h).2.2.trans (mul_le_mul_of_nonneg_left scale (by linarith))⟩


/-- §3 (3), the dyadic logarithmic blocks in the slow-scale sieve have
uniformly bounded reciprocal mass, including the lowest block. -/
theorem slow_dyadic_log_band_mass (P : Finset ℕ) (a : ℝ)
    (al : 20≤a) (pr : ∀ p∈P,p.Prime ∧ log p≤a)
    (band : a≤40 ∨ ∀ p∈P,a/2<log p) :
    reciprocalMass P≤10 := by
  rcases band with small|strip
  · let N := ⌊exp a⌋₊
    have n2 : 2≤N := Nat.le_floor (by norm_num <;> linarith [add_one_le_exp a])
    have ln : 0<log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
    have top : log (N:ℝ)≤a := (floor_exp_bounds a (by linarith)).2.2
    have sub : P⊆primesTo N := by
      intro p hp
      obtain ⟨pp,pl⟩ := pr p hp
      have up := (log_le_iff_le_exp (by exact_mod_cast pp.pos : (0:ℝ)<p)).mp pl
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor up)),pp⟩
    have bound : reciprocalMass P≤∑ p∈primesTo N,1/(p:ℝ) :=
      sum_le_sum_of_subset_of_nonneg sub fun p _ _=>by positivity
    have mert := prime_reciprocal_loglog_upper N n2
    have lp : 0<log (2:ℝ) := log_pos (by norm_num)
    have lo : (1/2:ℝ)≤log 2 := by
      have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1/2)
      rw [log_div one_ne_zero (by norm_num),log_one] at h
      linarith
    have hi : log (2:ℝ)≤1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    have ll : -log (log 2)≤1 := by
      have h := log_le_log (by norm_num : (0:ℝ)<1/2) lo
      rw [log_div one_ne_zero (by norm_num),log_one] at h
      linarith
    have l4 : log (4:ℝ)=2*log 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,log_pow]
      norm_num
    have q : log (4:ℝ)/log 2=2 := by rw [l4,mul_div_assoc,div_self lp.ne',mul_one]
    have l64 : log (64:ℝ)=6*log 2 := by
      rw [show (64:ℝ)=2^6 by norm_num,log_pow]
      norm_num
    have t : log (log N)≤6 := by
      refine (log_le_log ln (show log (N:ℝ)≤64 by linarith)).trans ?_
      rw [l64]
      linarith
    rw [q] at mert
    linarith
  · have h := prime_strip P (a/2) a (by linarith) (by linarith)
      (fun p hp=>⟨(pr p hp).1,strip p hp,(pr p hp).2⟩)
    apply le_of_mul_le_mul_left _ (show 0<a/2 by linarith)
    linarith [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
      log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]



/-- §§4–6 (5): logarithmic reciprocal mass bounds for the actual
external and significant prime pools. The regular pool starts above P₀;
the exceptional pool is counted separately. -/
theorem slow_actual_prime_pool_masses (M : ℕ) (x : ℝ) (z : ℕ → ℝ)
    (E : Finset ℕ) (x1 : 1 ≤ x)
    (v : 10000 ≤ Real.log (M:ℝ)/(Real.exp x)^3)
    (v₀ : 10000 ≤ Real.log (M:ℝ)/(4*x^2)) :
    let L := Real.log (M:ℝ)
    let B := Real.exp x
    let U := Real.exp (L/B^3)
    let P₀ := Real.exp (L/(4*x^2))
    let P := (primesTo M).filter (fun p : ℕ => U < (p:ℝ))
    let S := (primesTo M).filter (fun p : ℕ => U < (p:ℝ) ∧ 1/x^2 < z p)
    E ⊆ S → reciprocalMass E ≤ 1 →
    (∀ p ∈ S \ E, P₀ < (p:ℝ)) →
    reciprocalMass P ≤ (9/2)*x ∧
      reciprocalMass S ≤ 1+3*(1+Real.log x) := by
  classical
  intro L B U P₀ P S sub rare regular
  have xp : 0 < x := by linarith
  have Bp : 0 < B := Real.exp_pos _
  have logn : 0 ≤ Real.log x := Real.log_nonneg x1
  have Ln : 0 ≤ L := log_natCast_nonneg _
  have pTop (p : ℕ) (hp : p ∈ primesTo M) : p.Prime ∧ Real.log (p:ℝ) ≤ L := by
    obtain ⟨pr,pp⟩ := mem_filter.mp hp
    have pm : p ≤ M := Nat.le_of_lt_succ (mem_range.mp pr)
    exact ⟨pp,Real.log_le_log (by exact_mod_cast pp.pos) (by exact_mod_cast pm)⟩
  have ex : Real.exp (2*(3*x/2)) = B^3 := by
    dsimp [B]
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
    ring
  have scale : (L/B^3)*Real.exp (2*(3*x/2))=L := by
    rw [ex]
    field_simp [Bp.ne']
  have all := sieve_band_mass P (L/B^3) (3*x/2) v (by linarith)
    (by
      intro p hp
      obtain ⟨hm,hu⟩ := mem_filter.mp hp
      obtain ⟨pp,pl⟩ := pTop p hm
      have low := Real.log_lt_log (Real.exp_pos _) hu
      change Real.log (Real.exp (L/B^3)) < Real.log (p:ℝ) at low
      rw [Real.log_exp] at low
      exact ⟨pp,low,pl.trans_eq scale.symm⟩)
  have ex2 : Real.exp (2*Real.log x)=x^2 := by
    rw [show (2:ℝ)*Real.log x = ((2:ℕ):ℝ)*Real.log x by norm_num,
      Real.exp_nat_mul,Real.exp_log xp]
  have four : (4:ℝ) ≤ Real.exp 2 := by
    have h : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 2
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    exact hh
  have stretch : 4*x^2 ≤ Real.exp (2*(1+Real.log x)) := by
    rw [show 2*(1+Real.log x)=2+2*Real.log x by ring,Real.exp_add,ex2]
    exact mul_le_mul_of_nonneg_right four (by positivity)
  have scale₀ : L ≤ (L/(4*x^2))*Real.exp (2*(1+Real.log x)) := by
    calc
      L = (L/(4*x^2))*(4*x^2) := by field_simp [xp.ne'] <;> ring
      _ ≤ _ := mul_le_mul_of_nonneg_left stretch (by positivity)
  have reg := sieve_band_mass (S \ E) (L/(4*x^2)) (1+Real.log x)
    v₀ (by linarith)
    (by
      intro p hp
      obtain ⟨pp,pl⟩ := pTop p (mem_filter.mp (mem_sdiff.mp hp).1).1
      have low := Real.log_lt_log (Real.exp_pos _) (regular p hp)
      change Real.log (Real.exp (L/(4*x^2))) < Real.log (p:ℝ) at low
      rw [Real.log_exp] at low
      exact ⟨pp,low,pl.trans scale₀⟩)
  have eq : reciprocalMass (S \ E)+reciprocalMass E=reciprocalMass S :=
    sum_sdiff (f := fun p : ℕ => (1:ℝ)/p) sub
  exact ⟨by linarith only [all],by linarith only [eq,reg,rare]⟩

end Erdos708
