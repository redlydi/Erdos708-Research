import Erdos708.ProgressionCover
import Erdos708.IndependentObstruction
import Erdos708.PrimePowerBand
import Erdos708.Overlap

namespace Erdos708
open Finset

set_option maxHeartbeats 2000000 in
/-- The finite saving in Theorem 4 on the actual obstruction family.
The cofactor may be any positive integer, including the dyadic scale
of the report. The length is exactly the maximum of the family. -/
theorem tau_le_obstruction_transport (P : Finset ℕ) (T d s : ℕ)
    (dp : 0 < d) (prime : ∀ p ∈ P, p.Prime) (large : ∀ p ∈ P, T < p^2) :
    let A := insert 3 (obstructionSource P T d)
    let N := (obstructionSource P T d).card
    tau A (window s (A.sup id)) ≤ N + (∑ p ∈ P, (primesTo (T/(p*d))).card) +
      (∑ p ∈ P, (T/(p*d) - T/2/(p*d) - N/p)) + 1 := by
  classical
  intro A N
  let M := A.sup id
  let t := fun p => T/2/(p*d)
  let l := fun p => T/(p*d)-t p
  have endpt (p : ℕ) : t p+l p = T/(p*d) :=
    Nat.add_sub_of_le (Nat.div_le_div_right (Nat.div_le_self T 2))
  have win (p : ℕ) : window (t p) (l p) = Ioc (T/2/(p*d)) (T/(p*d)) := by
    unfold window
    rw [endpt]
  have repr : obstructionSource P T d =
      P.biUnion (fun p => (window (t p) (l p)).image (fun x => p*d*x)) := by
    ext a
    constructor
    · intro ha
      obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      obtain ⟨ip,ix⟩ := mem_sigma.mp hi
      exact mem_biUnion.mpr ⟨i.1,ip,mem_image.mpr ⟨i.2,by rwa [win],rfl⟩⟩
    · intro ha
      obtain ⟨p,hp,h⟩ := mem_biUnion.mp ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      rw [win] at hx
      exact mem_image.mpr ⟨⟨p,x⟩,mem_sigma.mpr ⟨hp,hx⟩,rfl⟩
  have total : N = ∑ p ∈ P, l p := obstruction_source_card P T d dp prime large
  have upper (a : ℕ) (ha : a ∈ A) : a ≤ M := le_sup (f := id) ha
  have apart (p : ℕ) (hp : p ∈ P) (i : ℕ) (hi : i ∈ P) : t i+l i < p := by
    rw [endpt,Nat.div_lt_iff_lt_mul (Nat.mul_pos (prime i hi).pos dp)]
    have h : T < p*i := by
      rcases le_total p i with h|h
      · exact (large p hp).trans_le (by rw [pow_two]; exact Nat.mul_le_mul_left p h)
      · exact (large i hi).trans_le (by rw [pow_two]; exact Nat.mul_le_mul_right i h)
    exact h.trans_le (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right i dp))
  have cap : N ≤ M/d := by
    have h : obstructionSource P T d ⊆ (window 0 M).filter (d ∣ ·) := by
      intro a ha
      have hi := upper a (mem_insert_of_mem ha)
      obtain ⟨i,h,rfl⟩ := mem_image.mp ha
      obtain ⟨ip,ix⟩ := mem_sigma.mp h
      have xp := Nat.zero_lt_of_lt (mem_Ioc.mp ix).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos (Nat.mul_pos (prime _ ip).pos dp) xp,
        by simpa using hi⟩,dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩
    have eq := countLevel_window 0 M d dp
    simp only [Nat.zero_add,Nat.zero_div,Nat.sub_zero] at eq
    exact (card_le_card h).trans eq.le
  have budget : d*(∑ i ∈ P, l i) ≤ M := by
    rw [← total,mul_comm]
    exact (Nat.le_div_iff_mul_le dp).mp cap
  have result := tau_le_band_progression P t l d s M dp prime apart budget
    ⟨upper _ (mem_insert_self ..),fun i hi x hx => upper _ (mem_insert_of_mem
      (show i*d*x ∈ obstructionSource P T d by
        rw [repr]
        exact mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨x,hx,rfl⟩⟩))⟩
  simp only [← repr,← total,endpt] at result
  exact result


/-- Exact two-sided rounding error for each quotient interval in §4. -/
private theorem obstruction_row_rounding (T d p : ℕ) (dp : 0 < d) (pp : 0 < p) :
    |((T/(p*d)-T/2/(p*d):ℕ):ℝ) - (T:ℝ)/(2*d)*(1/(p:ℝ))| ≤ 1 := by
  have qp := Nat.mul_pos pp dp
  have qr : (0:ℝ) < (p*d:ℕ) := by exact_mod_cast qp
  have q2p : 0 < 2*(p*d) := by positivity
  have q2r : (0:ℝ) < (2*(p*d):ℕ) := by exact_mod_cast q2p
  have cut : T/2/(p*d) ≤ T/(p*d) := Nat.div_le_div_right (Nat.div_le_self _ _)
  have lo : (T:ℝ)/(p*d:ℕ) < ((T/(p*d):ℕ):ℝ)+1 := by
    apply (div_lt_iff₀ qr).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul qp).mp (Nat.lt_succ_self (T/(p*d)))
  have hi : ((T/(p*d):ℕ):ℝ) ≤ (T:ℝ)/(p*d:ℕ) := by
    apply (le_div_iff₀ qr).mpr
    exact_mod_cast Nat.div_mul_le_self T (p*d)
  have eq : T/2/(p*d) = T/(2*(p*d)) := Nat.div_div_eq_div_mul _ _ _
  have lo2 : (T:ℝ)/(2*(p*d):ℕ) < ((T/2/(p*d):ℕ):ℝ)+1 := by
    rw [eq]
    apply (div_lt_iff₀ q2r).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul q2p).mp (Nat.lt_succ_self (T/(2*(p*d))))
  have hi2 : ((T/2/(p*d):ℕ):ℝ) ≤ (T:ℝ)/(2*(p*d):ℕ) := by
    rw [eq]
    apply (le_div_iff₀ q2r).mpr
    exact_mod_cast Nat.div_mul_le_self T (2*(p*d))
  have e : (T:ℝ)/(2*d)*(1/(p:ℝ)) =
      (T:ℝ)/(p*d:ℕ)-(T:ℝ)/(2*(p*d):ℕ) := by
    push_cast
    field_simp [pp.ne',dp.ne']
    <;> ring
  rw [Nat.cast_sub cut,e,abs_le]
  constructor <;> linarith only [lo,hi,lo2,hi2]

/-- The source size is the reciprocal prime mass times the common scale,
up to one row per prime, with no asymptotic assumptions. -/
theorem obstruction_source_rounding (P : Finset ℕ) (T d : ℕ)
    (dp : 0 < d) (prime : ∀ p ∈ P, p.Prime) (large : ∀ p ∈ P, T < p^2) :
    |((obstructionSource P T d).card:ℝ) -
      (T:ℝ)/(2*d)*(∑ p ∈ P, 1/(p:ℝ))| ≤ P.card := by
  rw [obstruction_source_card P T d dp prime large,Nat.cast_sum,mul_sum,← sum_sub_distrib]
  calc
    _ ≤ ∑ p ∈ P, |((T/(p*d)-T/2/(p*d):ℕ):ℝ) -
        (T:ℝ)/(2*d)*(1/(p:ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P, (1:ℝ) := sum_le_sum fun p hp =>
      obstruction_row_rounding T d p dp (prime p hp).pos
    _ = _ := by simp

/-- Quantitative §4 transport inequality. The explicitly stated gap
ensures no truncation of the prime deficit; the remaining rounding cost
is at most one per prime. -/
theorem tau_le_obstruction_transport_rounding (P : Finset ℕ) (T d s : ℕ)
    (dp : 0 < d) (prime : ∀ p ∈ P, p.Prime) (large : ∀ p ∈ P, T < p^2)
    (gap : ∀ p ∈ P, (T:ℝ)/(2*d)*(∑ q ∈ P, 1/(q:ℝ)) + P.card + p ≤
      (T:ℝ)/(2*d)) :
    let A := insert 3 (obstructionSource P T d)
    let N := (obstructionSource P T d).card
    (tau A (window s (A.sup id)):ℝ) ≤
      (2-(∑ p ∈ P, 1/(p:ℝ)))*(N:ℝ) +
        (∑ p ∈ P, ((primesTo (T/(p*d))).card:ℝ)) + P.card + 1 := by
  classical
  intro A N
  have count : N = ∑ p ∈ P, (T/(p*d)-T/2/(p*d)) :=
    obstruction_source_card P T d dp prime large
  have upper : (N:ℝ) ≤ (T:ℝ)/(2*d)*(∑ p ∈ P, 1/(p:ℝ)) + P.card := by
    have h := (abs_le.mp (obstruction_source_rounding P T d dp prime large)).2
    change (N:ℝ) - _ ≤ _ at h
    linarith only [h]
  have point (p : ℕ) (hp : p ∈ P) :
      N/p ≤ T/(p*d)-T/2/(p*d) := by
    have pp : (0:ℝ) < p := by exact_mod_cast (prime p hp).pos
    have g := gap p hp
    have h : (N:ℝ)/p ≤ (T:ℝ)/(2*d)*(1/(p:ℝ))-1 := by
      apply (div_le_iff₀ pp).mpr
      have e : ((T:ℝ)/(2*d)*(1/(p:ℝ))-1)*p = (T:ℝ)/(2*d)-p := by
        field_simp [pp.ne']
        <;> ring
      rw [e]
      linarith only [g,upper]
    have l := (abs_le.mp (obstruction_row_rounding T d p dp (prime p hp).pos)).1
    have f : ((N/p:ℕ):ℝ) ≤ (N:ℝ)/p := by
      apply (le_div_iff₀ pp).mpr
      exact_mod_cast Nat.div_mul_le_self N p
    exact_mod_cast (show ((N/p:ℕ):ℝ) ≤ ((T/(p*d)-T/2/(p*d):ℕ):ℝ) by
      linarith only [h,l,f])
  have savings (p : ℕ) (hp : p ∈ P) :
      (N:ℝ)*(1/(p:ℝ))-1 ≤ ((N/p:ℕ):ℝ) := by
    have pp : (0:ℝ) < p := by exact_mod_cast (prime p hp).pos
    have h : (N:ℝ)/p < ((N/p:ℕ):ℝ)+1 := by
      apply (div_lt_iff₀ pp).mpr
      exact_mod_cast (Nat.div_lt_iff_lt_mul (prime p hp).pos).mp (Nat.lt_succ_self (N/p))
    rw [mul_one_div]
    linarith only [h]
  have sum := sum_le_sum savings
  rw [sum_sub_distrib,← mul_sum] at sum
  simp only [sum_const, nsmul_eq_mul, mul_one] at sum
  have cost := tau_le_obstruction_transport P T d s dp prime large
  change tau A (window s (A.sup id)) ≤ N + _ + _ + 1 at cost
  have cr : (tau A (window s (A.sup id)):ℝ) ≤
      (N:ℝ) + (∑ p ∈ P, ((primesTo (T/(p*d))).card:ℝ)) +
      (∑ p ∈ P, ((T/(p*d)-T/2/(p*d)-N/p:ℕ):ℝ)) + 1 := by
    exact_mod_cast cost
  have eqsum : (∑ p ∈ P, ((T/(p*d)-T/2/(p*d)-N/p:ℕ):ℝ)) =
      (N:ℝ) - (∑ p ∈ P, ((N/p:ℕ):ℝ)) := by
    rw [show (N:ℝ) = ∑ p ∈ P, ((T/(p*d)-T/2/(p*d):ℕ):ℝ) by
      exact_mod_cast count,← sum_sub_distrib]
    exact sum_congr rfl fun p hp => Nat.cast_sub (point p hp)
  rw [eqsum] at cr
  nlinarith only [cr,sum]


open Filter Real

set_option maxHeartbeats 4000000 in
/-- Theorem 4 of interval transport, for the full real-endpoint prime band.
The estimate is uniform over positive shifts and all positive common
cofactors at most T^(1/10), including the original dyadic cofactor. -/
theorem tau_le_obstruction_transport_uniform (ε : ℝ) (ep : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ d : ℕ, 0 < d →
      (d:ℝ) ≤ exp (log (T:ℝ)/10) → ∀ s : ℕ,
      let P := primesTo ⌊exp ((3/4:ℝ)*log (T:ℝ))⌋₊ \
        primesTo ⌊exp ((13/20:ℝ)*log (T:ℝ))⌋₊
      let A := insert 3 (obstructionSource P T d)
      (tau A (window s (A.sup id)):ℝ) ≤ (2-log (15/13)+ε)*(A.card:ℝ) := by
  classical
  let ell : ℝ := log (15/13)
  have elp : 0 < ell := log_pos (by norm_num)
  have elu : ell ≤ 1/4 := by
    have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<15/13)
    dsimp [ell]
    linarith only [h]
  let η : ℝ := min (ε/4) (min (ell/4) (1/8))
  have ηp : 0 < η := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have ηe : η ≤ ε/4 := min_le_left _ _
  have ηl : η ≤ ell/4 := (min_le_right _ _).trans (min_le_left _ _)
  have ηu : η ≤ 1/8 := (min_le_right _ _).trans (min_le_right _ _)
  let C : ℝ := 6+2*log 4
  have Cp : 0<C := by dsimp [C]; linarith [log_pos (by norm_num : (1:ℝ)<4)]
  obtain ⟨K,hK⟩ := prime_power_band_mass_limit (13/20) (3/4)
    (by norm_num) (by norm_num) η ηp
  have lt : Tendsto (fun T : ℕ => log (T:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ),lt.eventually_ge_atTop K,
    lt.eventually_ge_atTop ((20/3:ℝ)*(4+16/(η*ell))),
    lt.eventually_ge_atTop ((20/3:ℝ)*(2*C/η+1))] with T ht hk he hc
  intro d dp dcap s P A
  let t := log (T:ℝ)
  let U := exp (3/4*t)
  let E := exp (3/20*t)
  let S := (T:ℝ)/(2*d)
  let N := (obstructionSource P T d).card
  let m := ∑ p ∈ P, 1/(p:ℝ)
  have Tp : (0:ℝ)<T := by exact_mod_cast (show 0<T by omega)
  have tp : 0<t := log_pos (by exact_mod_cast (show 1<T by omega))
  have dr : (0:ℝ)<d := by exact_mod_cast dp
  have Sp : 0<S := by dsimp [S]; positivity
  have Up : 0<U := exp_pos _
  have Ep : 0<E := exp_pos _
  have U1 : 1≤U := one_le_exp_iff.mpr (mul_nonneg (by norm_num) tp.le)
  have epower : U*E*exp (t/10) = (T:ℝ) := by
    dsimp [U,E]
    rw [← exp_add,← exp_add,show 3/4*t+3/20*t+t/10=t by ring]
    exact exp_log Tp
  have scaled : U*E/2 ≤ S := by
    apply (le_div_iff₀ (by positivity : (0:ℝ)<2*d)).mpr
    calc
      _ = U*E*d := by ring
      _ ≤ U*E*exp (t/10) := mul_le_mul_of_nonneg_left dcap (by positivity)
      _ = _ := epower
  change (20/3:ℝ)*(4+16/(η*ell))≤t at he
  have eb : 4+16/(η*ell)≤3/20*t := by linarith only [he]
  have elow : 16/(η*ell)≤E := by
    dsimp [E]
    linarith only [eb,add_one_le_exp (3/20*t)]
  have E4 : 4≤E := by
    dsimp [E]
    linarith only [eb,add_one_le_exp (3/20*t),show 0≤16/(η*ell) by positivity]
  have eprod := (div_le_iff₀ (mul_pos ηp elp)).mp elow
  have errorU : 3*U ≤ η*ell/2*S := by
    have h := mul_le_mul_of_nonneg_left eprod Up.le
    have j := mul_le_mul_of_nonneg_left scaled (show 0≤η*ell/2 by positivity)
    nlinarith only [h,j,Up.le]
  have prime (p : ℕ) (hp : p∈P) : p.Prime :=
    (mem_filter.mp (mem_sdiff.mp hp).1).2
  have upper (p : ℕ) (hp : p∈P) : (p:ℝ)≤U := by
    have h := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (mem_sdiff.mp hp).1).1)
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (exp_pos _).le)
  have lower (p : ℕ) (hp : p∈P) : exp (13/20*t)<(p:ℝ) := by
    have h : ⌊exp (13/20*t)⌋₊<p := by
      apply lt_of_not_ge
      intro hh
      exact (mem_sdiff.mp hp).2 (mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le hh),prime p hp⟩)
    exact (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast Nat.succ_le_of_lt h)
  have large (p : ℕ) (hp : p∈P) : T<p^2 := by
    have z : (T:ℝ)≤(exp (13/20*t))^2 := by
      rw [← Real.exp_nat_mul,show (T:ℝ)=exp t from (exp_log Tp).symm]
      exact exp_le_exp.mpr (by nlinarith only [tp])
    exact_mod_cast z.trans_lt (pow_lt_pow_left₀ (lower p hp) (exp_pos _).le (by decide : (2:ℕ)≠0))
  have pc : (P.card:ℝ)≤2*U := by
    have sub : P⊆range (⌊U⌋₊+1) :=
      fun p hp=>(mem_filter.mp (mem_sdiff.mp hp).1).1
    have h : (P.card:ℝ)≤((range (⌊U⌋₊+1)).card:ℝ) := by
      exact_mod_cast card_le_card sub
    rw [card_range,Nat.cast_add,Nat.cast_one] at h
    linarith only [h,Nat.floor_le Up.le,U1]
  have mass : |m-ell|<η := by
    have h := hK t hk
    change |(∑ p∈P,1/(p:ℝ))-log ((3/4:ℝ)/(13/20))|<η at h
    simpa only [m,ell,show ((3/4:ℝ)/(13/20))=15/13 by norm_num] using h
  have ml : ell-η≤m := by linarith only [(abs_lt.mp mass).1]
  have mu : m≤ell+η := by linarith only [(abs_lt.mp mass).2]
  have mlow : 3*ell/4≤m := by linarith only [ml,ηl]
  have mhigh : m≤1/2 := by linarith only [mu,elu,ηu]
  have rounding := abs_le.mp (obstruction_source_rounding P T d dp prime large)
  change -(P.card:ℝ)≤(N:ℝ)-S*m ∧ (N:ℝ)-S*m≤P.card at rounding
  have cardE : (P.card:ℝ)≤η*ell/2*S := by linarith only [pc,errorU,Up.le]
  have Nlow : ell/2*S≤(N:ℝ) := by
    have h := mul_le_mul_of_nonneg_left mlow Sp.le
    have j := mul_le_mul_of_nonneg_right ηu (show 0≤ell/2*S by positivity)
    nlinarith only [h,j,cardE,rounding.1,mul_nonneg elp.le Sp.le]
  have smallErr : (P.card:ℝ)+1≤η*(N:ℝ) := by
    have h := mul_le_mul_of_nonneg_left Nlow ηp.le
    nlinarith only [pc,errorU,U1,h]
  have gap (p : ℕ) (hp : p∈P) : S*m+P.card+p≤S := by
    have h := mul_le_mul_of_nonneg_left mhigh Sp.le
    have j := mul_le_mul_of_nonneg_right ηu (show 0≤ell/2*S by positivity)
    have k := mul_le_mul_of_nonneg_right elu (show 0≤S by positivity)
    nlinarith only [h,j,k,pc,upper p hp,errorU,Sp.le]
  have count : N=∑ p∈P,(T/(p*d)-T/2/(p*d)) :=
    obstruction_source_card P T d dp prime large
  have Hsum : (∑ p∈P, ((T/(p*d):ℕ):ℝ))≤2*N := by
    have point (p : ℕ) : T/(p*d)≤2*(T/(p*d)-T/2/(p*d)) := by
      have e : T/2/(p*d)=(T/(p*d))/2 := by
        rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm 2]
      rw [e]
      omega
    calc
      _ ≤ ∑ p∈P, (2:ℝ)*((T/(p*d)-T/2/(p*d):ℕ):ℝ) :=
        sum_le_sum fun p _ => by exact_mod_cast point p
      _ = _ := by rw [← mul_sum,show (N:ℝ)=∑ p∈P, ((T/(p*d)-T/2/(p*d):ℕ):ℝ) by exact_mod_cast count]
  have primeCost (p : ℕ) (hp : p∈P) :
      ((primesTo (T/(p*d))).card:ℝ)≤η/2*((T/(p*d):ℕ):ℝ) := by
    let H := T/(p*d)
    let q := p*d
    have qp : 0<q := Nat.mul_pos (prime p hp).pos dp
    have qr : (0:ℝ)<q := by exact_mod_cast qp
    have pr : (0:ℝ)<p := by exact_mod_cast (prime p hp).pos
    have ratio : E≤(T:ℝ)/q := by
      apply (le_div_iff₀ qr).mpr
      change E*((p*d:ℕ):ℝ)≤_
      push_cast
      calc
        _ ≤ E*(U*exp (t/10)) := mul_le_mul_of_nonneg_left
          (mul_le_mul (upper p hp) dcap dr.le Up.le) Ep.le
        _ = _ := by rw [← epower]; ring
    have floor : (T:ℝ)/q < (H:ℝ)+1 := by
      apply (div_lt_iff₀ qr).mpr
      exact_mod_cast (Nat.div_lt_iff_lt_mul qp).mp (Nat.lt_succ_self H)
    have H2 : (2:ℝ)≤H := by linarith only [ratio,floor,E4]
    have Hn : 1<H := by exact_mod_cast (show (1:ℝ)<H by linarith only [H2])
    have Hhalf : E/2≤(H:ℝ) := by linarith only [ratio,floor,E4]
    have hlog := log_le_log (by positivity : 0<E/2) Hhalf
    rw [log_div Ep.ne' (by norm_num)] at hlog
    have e : log E=3/20*t := by simp [E]
    rw [e] at hlog
    have l2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    change (20/3:ℝ)*(2*C/η+1)≤t at hc
    have loglower : 2*C/η≤log (H:ℝ) := by linarith only [hc,hlog,l2]
    have est := prime_count_log_bound H Hn
    change (1+((primesTo H).card:ℝ))*log H≤C*H at est
    have ln : 0≤log (H:ℝ) := log_nonneg (by linarith only [H2])
    have h := mul_le_mul_of_nonneg_left loglower (show 0≤((primesTo H).card:ℝ) by positivity)
    have k : ((primesTo H).card:ℝ)*(2*C/η)≤C*H := by
      calc
        _ ≤ ((primesTo H).card:ℝ)*log H := h
        _ ≤ (1+((primesTo H).card:ℝ))*log H :=
          mul_le_mul_of_nonneg_right (by linarith) ln
        _ ≤ _ := est
    have k' := mul_le_mul_of_nonneg_right k ηp.le
    have eq : ((primesTo H).card:ℝ)*(2*C/η)*η=2*C*((primesTo H).card:ℝ) := by
      field_simp [ηp.ne'] <;> ring
    rw [eq] at k'
    change ((primesTo H).card:ℝ)≤η/2*(H:ℝ)
    apply le_of_mul_le_mul_left _ Cp
    calc
      C*((primesTo H).card:ℝ) = (2*C*((primesTo H).card:ℝ))/2 := by ring
      _ ≤ (C*H*η)/2 := div_le_div_of_nonneg_right k' (by norm_num)
      _ = C*(η/2*(H:ℝ)) := by ring
  have costP : (∑ p∈P, ((primesTo (T/(p*d))).card:ℝ))≤η*N := by
    calc
      _ ≤ ∑ p∈P, η/2*((T/(p*d):ℕ):ℝ) := sum_le_sum primeCost
      _ = η/2*(∑ p∈P, ((T/(p*d):ℕ):ℝ)) := by rw [mul_sum]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left Hsum (show 0≤η/2 by positivity)
        nlinarith only [h]
  have cost := tau_le_obstruction_transport_rounding P T d s dp prime large gap
  change (tau A (window s (A.sup id)):ℝ)≤(2-m)*(N:ℝ)+_+P.card+1 at cost
  have Nle : (N:ℝ)≤A.card := by exact_mod_cast (card_le_card (subset_insert 3 (obstructionSource P T d)))
  have coeff : 0≤2-ell+ε := by linarith only [elu,ep]
  have first : (tau A (window s (A.sup id)):ℝ)≤(2-ell+ε)*(N:ℝ) := by
    have h := mul_le_mul_of_nonneg_right ml (show 0≤(N:ℝ) by positivity)
    have j := mul_le_mul_of_nonneg_right ηe (show 0≤(N:ℝ) by positivity)
    nlinarith only [h,j,cost,costP,smallErr,show 0≤η*(N:ℝ) by positivity]
  exact first.trans (mul_le_mul_of_nonneg_left Nle coeff)

 /-- Specialization to the exact dyadic common factor of the source report. -/
theorem tau_le_obstruction_transport_dyadic (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ T : ℕ in atTop, ∀ s : ℕ,
      let d := 2^⌊log (T:ℝ)/(10*log 2)⌋₊
      let P := primesTo ⌊exp ((3/4:ℝ)*log (T:ℝ))⌋₊ \
        primesTo ⌊exp ((13/20:ℝ)*log (T:ℝ))⌋₊
      let A := insert 3 (obstructionSource P T d)
      (tau A (window s (A.sup id)):ℝ) ≤ (2-log (15/13)+ε)*(A.card:ℝ) := by
  filter_upwards [tau_le_obstruction_transport_uniform ε ep,eventually_ge_atTop (2:ℕ)] with T h hT
  intro s d P A
  let b := ⌊log (T:ℝ)/(10*log 2)⌋₊
  have lp : 0<log (2:ℝ) := log_pos (by norm_num)
  have ln : 0≤log (T:ℝ) := log_nonneg (by exact_mod_cast (show 1≤T by omega))
  have bl : (b:ℝ)≤log (T:ℝ)/(10*log 2) := Nat.floor_le (by positivity)
  have q := (le_div_iff₀ (by positivity : 0<10*log (2:ℝ))).mp bl
  have bd : (d:ℝ)≤exp (log (T:ℝ)/10) := by
    have eq : (d:ℝ)=exp ((b:ℝ)*log 2) := by
      change ((2^b:ℕ):ℝ)=_
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num),Nat.cast_pow,Nat.cast_ofNat]
    rw [eq]
    exact exp_le_exp.mpr (by nlinarith only [q])
  exact h d (by dsimp [d]; positivity) bd s

end Erdos708
