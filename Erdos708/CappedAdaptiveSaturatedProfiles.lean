import Erdos708.CappedActualSaturatedRelative
import Erdos708.CappedActualSaturatedSieve
namespace Erdos708
open Finset Filter Real
noncomputable section
/-- §5 (9), the single omitted external base expense, even after
multiplication by B, is uniformly small relative to reference mass. -/
theorem capped_one_external_base_expense_uniform_at_cutoff (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      ∀ (k : ℕ) (H : ℝ),
      let U := cappedAdaptiveU M A
      2≤U → (U:ℝ)≤H →
      let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
      let Q := k.primeFactors \ primesTo U
      Q.card ≤ 1 →
      cappedAdaptiveB M A*((H+1)*(∑ p ∈ Q, 1/(p:ℝ))+(Q.card:ℝ)) ≤ ε*(H*Pu) := by
  let C := exp (1+log 4/log 2-log (log 2)+2/log 2)
  have cp : 0<C := exp_pos _
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lt.eventually_ge_atTop (2:ℝ),capped_actual_adaptive_scales,
    capped_actual_adaptive_V_budget (ε/(8*C)) (by positivity)]
    with M lpow scales small
  intro A range k H U hu Hu Pu Q one
  let L := log (M:ℝ)
  let V := cappedAdaptiveV M A
  let B := cappedAdaptiveB M A
  have H1 : 1≤H := (show (1:ℝ)≤(U:ℝ) by exact_mod_cast (show 1≤U by omega)).trans Hu
  have Hp : 0<H := zero_lt_one.trans_le H1
  have lp : 0<L := (by norm_num : (0:ℝ)<2).trans_le lpow
  have up : 0<U := by omega
  have Ur : (0:ℝ)<U := Nat.cast_pos.mpr up
  have lU : 0<log (U:ℝ) := log_pos (by exact_mod_cast (show 1<U by omega))
  have f : L^2≤exp V := (scales A range).1
  have f2 : L^2/2 ≤ (U:ℝ) := by
    have low : L^2/2+1 ≤ exp V := (show L^2/2+1≤L^2 by nlinarith only [lpow]).trans f
    exact (le_sub_iff_add_le.mpr low).trans (sub_le_iff_le_add.mpr (Nat.lt_floor_add_one (exp V)).le)
  have Vup : log (U:ℝ)≤V := by
    simpa only [log_exp] using log_le_log Ur (Nat.floor_le (exp_pos V).le)
  have prod : 1 ≤ (C*Pu)*V := by
    have mertens := prime_mertens_product_lower U hu
    change 1/log (U:ℝ) ≤ C*Pu at mertens
    have low := (div_le_iff₀ lU).mp mertens
    have nn := (show 0≤1/log (U:ℝ) by positivity).trans mertens
    exact low.trans (mul_le_mul_of_nonneg_left Vup nn)
  have mass0 : 0≤H*Pu := mul_nonneg Hp.le (prod_nonneg (fun p hp => by
    have pp : p.Prime := (mem_filter.mp hp).2
    have p1 : (1:ℝ)≤p := by exact_mod_cast pp.one_lt.le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr p1)))
  have invU : 1/(U:ℝ)≤2/L^2 := by
    convert one_div_le_one_div_of_le (show 0<L^2/2 by positivity) f2 using 1
    ring
  have invH : 1/H≤2/L^2 := (one_div_le_one_div_of_le Ur Hu).trans invU
  have b0 : 0≤B := (log_nonneg (show 1≤L by linarith only [lpow])).trans (le_max_right _ _)
  have bl : B≤L := max_le (by linarith only [range,lp]) (log_le_self lp.le)
  have finite := capped_one_external_base_expense k U H up H1 one
  change B*((H+1)*(∑ p ∈ Q, 1/(p:ℝ))+(Q.card:ℝ)) ≤ ε*(H*Pu)
  calc
    _ ≤ B*(2*(1/(U:ℝ)+1/H)*H) := mul_le_mul_of_nonneg_left finite b0
    _ ≤ L*(2*(2/L^2+2/L^2)*H) :=
      mul_le_mul bl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (add_le_add invU invH) (by norm_num)) Hp.le)
        (by positivity) lp.le
    _ = 8*(H/L) := by field_simp [lp.ne']; ring
    _ ≤ 8*((H/L)*((C*Pu)*V)) := by
      have h := mul_le_mul_of_nonneg_left prod (show 0≤H/L by positivity)
      rw [mul_one] at h
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    _ = ((8*C)*(V/L))*(H*Pu) := by ring
    _ ≤ _ := by
      have h := (le_div_iff₀ (show 0<8*C by positivity)).mp (small A range)
      exact mul_le_mul_of_nonneg_right (by simpa only [mul_comm] using h) mass0

/-- §5 (9), uniform relative comparison with explicit capped adaptive
parameters and a zero- or one-external-base actual exact bank. -/
theorem capped_saturated_actual_relative_bank_at_cutoff (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      ∀ (s k : ℕ), 0<k →
      let U := cappedAdaptiveU M A
      2 ≤ U → 20 ≤ log (U:ℝ) → 21 ≤ cappedAdaptiveEll M A →
      (U:ℝ) ≤ (M:ℝ)/k → exp (200*cappedAdaptiveEll M A*log (U:ℝ)) ≤ (M:ℝ)/k →
      let Q := k.primeFactors \ primesTo U
      Q.card ≤ 1 →
      ∀ S : Finset ℕ, S ⊆ cappedActualExactBank 0 M k U →
      (cappedAdaptiveB M A-ε)*(S.card:ℝ) ≤
        cappedAdaptiveB M A*((cappedActualExactBank s M k U).card:ℝ) := by
  have ep2 : 0<ε/2 := by positivity
  have lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp lt
  filter_upwards [capped_one_external_base_expense_uniform_at_cutoff (ε/2) ep2,
    capped_saturated_sieve_error_uniform (ε/2) ep2, dt.eventually_ge_atTop ε]
    with M expense sieve hd
  intro A range s k kp U hu vl el Hu len Q one S sub
  let B := cappedAdaptiveB M A
  let ell := cappedAdaptiveEll M A
  let H := (M:ℝ)/k
  let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
  let alpha := 5*exp (9/10)*exp (-90*ell)
  let cost := (H+1)*(∑ p ∈ Q, 1/(p:ℝ))+(Q.card:ℝ)
  have src := capped_actual_exact_bank_bounds 0 M k U ell kp hu vl el len
  have tgt := capped_actual_exact_bank_bounds s M k U ell kp hu vl el len
  have src' : (S.card:ℝ) ≤ (1+alpha)*(H*V) :=
    (Nat.cast_le.mpr (card_le_card sub)).trans src.2
  have tgt' : (1-alpha)*(H*V)-cost ≤ ((cappedActualExactBank s M k U).card:ℝ) := tgt.1
  have be : ε ≤ B := hd.trans (le_max_right _ _)
  have ap : 0 ≤ alpha := by dsimp [alpha]; positivity
  have rp : 0 ≤ H*V := mul_nonneg (le_trans (Nat.cast_nonneg U) Hu) (prod_nonneg (fun p hp => by
    have pp : p.Prime := (mem_filter.mp hp).2
    have p1 : (1:ℝ)≤p := by exact_mod_cast pp.one_lt.le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr p1)))
  have hx : B*cost ≤ (ε/2)*(H*V) := expense A range k H hu Hu one
  have hy : B*(2*alpha) ≤ ε/2 := sieve A
  have hy' := mul_le_mul_of_nonneg_right hy rp
  apply capped_saturated_relative_count B ε alpha (H*V) _ _ cost ep.le ap rp be src' tgt'
  rw [mul_add, ← mul_assoc B]
  exact (add_le_add hy' hx).trans_eq (by ring)



/-- A retained profile's real cutoff admits a natural floor without
losing the at-most-one oversized atom property. -/
theorem capped_saturated_floor_geometry (N H : ℝ) (N4 : 4 ≤ N) (hp : 0 < H)
    (room : H ≤ sqrt N / 2) :
    N ≤ ((⌊N/H⌋₊:ℕ):ℝ)^2 ∧
      ∀ v : ℕ, 0 < v → v ≤ ⌊N/H⌋₊ → H ≤ N/v := by
  let T := ⌊N/H⌋₊
  have sq : (sqrt N)^2 = N := sq_sqrt (by linarith)
  have ss : 1 ≤ sqrt N := (le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hh : sqrt N+1 ≤ N/H := by
    apply (le_div_iff₀ hp).mpr
    have m := mul_le_mul_of_nonneg_left room (show 0≤sqrt N+1 by positivity)
    have nn := mul_nonneg (sqrt_nonneg N) (sub_nonneg.mpr ss)
    nlinarith only [m,nn,sq]
  have low : sqrt N ≤ (T:ℝ) := by
    have ht := Nat.lt_floor_add_one (N/H)
    change N/H < (T:ℝ)+1 at ht
    linarith only [hh,ht]
  constructor
  · exact sq.ge.trans (pow_le_pow_left₀ (sqrt_nonneg _) low 2)
  · intro v vp vl
    have vr : 0<(v:ℝ) := Nat.cast_pos.mpr vp
    have vv : (v:ℝ)≤N/H := (Nat.cast_le.mpr vl).trans (Nat.floor_le (by positivity))
    have p := (le_div_iff₀ hp).mp vv
    exact (le_div_iff₀ vr).mpr (by simpa only [mul_comm] using p)

/-- The base bank h contains no external base, and h·p^j contains at
most one, since h is U-smooth. -/
theorem capped_saturated_label_one_base (h U p j : ℕ) (_hp : 0<h)
    (pp : p.Prime) (smooth : ∀ q : ℕ, q.Prime → q ∣ h → q ≤ U) :
    ((h*p^j).primeFactors \ primesTo U).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  have eq (q : ℕ) (hq : q ∈ (h*p^j).primeFactors \ primesTo U) : q = p := by
    obtain ⟨qr,qu⟩ := mem_sdiff.mp hq
    have qp := Nat.prime_of_mem_primeFactors qr
    rcases qp.dvd_mul.mp (Nat.dvd_of_mem_primeFactors qr) with qh | qpow
    · have hqU := smooth q qp qh
      exact False.elim (qu (mem_filter.mpr ⟨mem_range.mpr (by omega),qp⟩))
    · rcases pp.eq_one_or_self_of_dvd _ (qp.dvd_of_dvd_pow qpow) with qq | qq
      · exact False.elim (qp.ne_one qq)
      · exact qq
  intro u hu v hv
  exact (eq u hu).trans (eq v hv).symm

/-- Eventual geometry for the h-only and one-atom banks of §5(9). -/
theorem capped_saturated_actual_floor_geometry :
    ∀ᶠ M : ℕ in Filter.atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ N : ℝ, (M:ℝ)^(1/5:ℝ) ≤ N →
      let U := cappedAdaptiveU M A
      let ell := cappedAdaptiveEll M A
      let H := cappedAdaptiveHStar M A
      2≤U ∧ 20≤log (U:ℝ) ∧ 21≤ell ∧ 0<H ∧ (U:ℝ)≤H ∧
        exp (200*ell*log (U:ℝ)) ≤ H ∧ H≤N ∧
        N≤((⌊N/H⌋₊:ℕ):ℝ)^2 ∧
        ∀ v : ℕ, 0<v → v≤⌊N/H⌋₊ → H≤N/v := by
  have mt : Filter.Tendsto (fun M : ℕ => (M:ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have lt := tendsto_log_atTop.comp mt
  have dt := tendsto_log_atTop.comp lt
  have et := tendsto_log_atTop.comp dt
  have grow := (tendsto_rpow_atTop (show (0:ℝ)<1/10 by norm_num)).comp mt
  filter_upwards [Filter.eventually_ge_atTop (2:ℕ),dt.eventually_ge_atTop 20,
    et.eventually_ge_atTop 21,grow.eventually_ge_atTop 4,
    capped_actual_adaptive_lower_scales 1 le_rfl,capped_actual_adaptive_bank_geometry]
    with M hm d20 e21 g lowerScale geo
  intro A range lower N nle U ell H
  let L := log (M:ℝ)
  let D := log L
  let B := cappedAdaptiveB M A
  let f := cappedAdaptiveF M A
  let V := cappedAdaptiveV M A
  change 20≤D at d20
  have d0 : 0<D := by linarith only [d20]
  have mr : (1:ℝ)≤M := by exact_mod_cast (show 1≤M by omega)
  change 4≤(M:ℝ)^(1/10:ℝ) at g
  have ell21 : 21≤ell := e21.trans (log_le_log d0 (le_max_right _ _))
  have f1 : 1≤f := (lowerScale A (by simpa only [one_pow,one_mul] using lower)).1
  have ek : cappedAdaptiveKappa M A/4 ≤ (1/10:ℝ) := by
    change (1/(ell*f))/4 ≤ _
    have ef : (21:ℝ)≤ell*f := by
      have hh := mul_le_mul ell21 f1 zero_le_one (show 0≤ell by linarith)
      simpa only [mul_one] using hh
    have rr := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<21) ef
    linarith only [rr]
  have cl : cappedAdaptivePZero M A ≤ (M:ℝ)^(1/10:ℝ) :=
    rpow_le_rpow_of_exponent_le mr ek
  have sq : (M:ℝ)^(1/10:ℝ)*(M:ℝ)^(1/10:ℝ) = (M:ℝ)^(1/5:ℝ) := by
    rw [← rpow_add (by positivity),show (1/10:ℝ)+1/10=1/5 by norm_num]
  have h4 : 4*cappedAdaptivePZero M A ≤ N :=
    (mul_le_mul g cl (show 0≤cappedAdaptivePZero M A from rpow_nonneg (by positivity) _) (by linarith only [g])).trans (sq.le.trans nle)
  have p0 : cappedAdaptivePZero M A≤N/4 := by linarith only [h4]
  obtain ⟨hu,lu,_,h16,_,Uh,Hs⟩ := geo A range lower (N/4) p0
  have N4 : 4≤N := by linarith only [h16]
  have N0 : 0≤N := by linarith only [N4]
  have hv : 0<H := rpow_pos_of_pos (exp_pos _) _
  have sr : sqrt (N/4) = sqrt N/2 := by
    rw [sqrt_div N0, show (4:ℝ)=2^2 by norm_num, sqrt_sq (by norm_num : (0:ℝ)≤2)]
  have Hhalf : H≤sqrt N/2 := Hs.trans_eq sr
  have Hlen : exp (200*ell*log (U:ℝ))≤H := by
    have up : 0<(U:ℝ) := by exact_mod_cast (show 0<U by omega)
    have uv : log (U:ℝ)≤V := by
      simpa only [log_exp] using log_le_log up (Nat.floor_le (exp_pos V).le)
    change _ ≤ (exp V)^(200*ell)
    rw [rpow_def_of_pos (exp_pos V),log_exp]
    apply exp_le_exp.mpr
    simpa only [mul_comm V] using mul_le_mul_of_nonneg_left uv (show 0≤200*ell by positivity)
  have HN : H≤N := Hs.trans (by
    apply sqrt_le_iff.mpr
    constructor
    · exact N0
    · nlinarith only [N4,mul_nonneg (show 0≤N-4 by linarith only [N4]) N0])
  obtain ⟨t1,t2⟩ := capped_saturated_floor_geometry N H N4 hv Hhalf
  exact ⟨hu,lu,ell21,hv,Uh,Hlen,HN,t1,t2⟩



theorem capped_saturated_smooth_factorization (U b p : ℕ) :
    (cappedAdaptiveSmoothPart U b).factorization p =
      if p ∈ primesTo U then b.factorization p else 0 := by
  classical
  unfold cappedAdaptiveSmoothPart
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (mem_filter.mp hq).2.ne_zero),
    Finsupp.finset_sum_apply]
  have term (q : ℕ) (hq : q ∈ primesTo U) :
      (q^b.factorization q).factorization p = if q=p then b.factorization p else 0 := by
    have qp := (mem_filter.mp hq).2
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    by_cases e : q=p
    · subst q; rw [if_pos rfl,qp.factorization_self,mul_one]
    · by_cases p1 : p=1
      · subst p
        simp [e]
      · have hnot : ¬ p ∣ q := by
          intro hp
          exact (qp.eq_one_or_self_of_dvd p hp).elim p1 (fun h => e h.symm)
        rw [if_neg e,Nat.factorization_eq_zero_of_not_dvd hnot,mul_zero]
  simp_rw [sum_congr rfl term]
  rw [sum_ite_eq']
  
theorem capped_saturated_smooth_bank (s M U b : ℕ) (hb : b ∈ window s M) :
    b ∈ cappedActualExactBank s M (cappedAdaptiveSmoothPart U b) U := by
  let h := cappedAdaptiveSmoothPart U b
  have bp : 0 < b := Nat.zero_lt_of_lt (mem_Ioc.mp hb).1
  have hd : h ∣ b := capped_actual_smooth_dvd U b bp
  have hp := Nat.pos_of_dvd_of_pos hd bp
  have qp : b/h ≠ 0 := by
    intro q0
    have e := Nat.div_mul_cancel hd
    rw [q0,zero_mul] at e
    exact bp.ne' e.symm
  have clean (p : ℕ) (pm : p ∈ primesTo U) : ¬p ∣ b/h := by
    intro pd
    have pp := (mem_filter.mp pm).2
    have f := capped_saturated_smooth_factorization U b p
    rw [if_pos pm] at f
    have e := congrArg (fun x : ℕ => x.factorization p) (Nat.div_mul_cancel hd)
    change (b/h*h).factorization p = b.factorization p at e
    rw [Nat.factorization_mul qp hp.ne',Finsupp.add_apply] at e
    change h.factorization p = b.factorization p at f
    have w := pp.factorization_pos_of_dvd qp pd
    omega
  have cop : h.Coprime (b/h) := by
    apply Nat.coprime_of_dvd
    intro p pp ph
    have fn := pp.factorization_pos_of_dvd hp.ne' ph
    have hpm : p ∈ primesTo U := by
      by_contra miss
      have ex := capped_saturated_smooth_factorization U b p
      rw [if_neg miss] at ex
      change 0<h.factorization p at fn
      change h.factorization p = 0 at ex
      omega
    exact clean p hpm
  exact mem_filter.mpr ⟨hb,hd,cop,clean⟩

/-- Actual smooth-profile labels are exactly the exact h-banks, so
different h cannot spend the same target hinge. -/
theorem capped_saturated_smooth_bank_eq (s M U h : ℕ) (hp : 0<h)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ h → p ≤ U) :
    cappedActualExactBank s M h U =
      (window s M).filter (fun b => cappedAdaptiveSmoothPart U b = h) := by
  ext b
  constructor
  · intro hb
    obtain ⟨bw,hd,_,clean⟩ := mem_filter.mp hb
    have bp : 0 < b := Nat.zero_lt_of_lt (mem_Ioc.mp bw).1
    have gp : 0 < cappedAdaptiveSmoothPart U b :=
      Nat.pos_of_dvd_of_pos (capped_actual_smooth_dvd U b bp) bp
    have qp : b/h ≠ 0 := by
      intro q0
      have e := Nat.div_mul_cancel hd
      rw [q0,zero_mul] at e
      exact bp.ne' e.symm
    refine mem_filter.mpr ⟨bw,Nat.factorization_inj gp.ne' hp.ne' ?_⟩
    ext p
    have f := capped_saturated_smooth_factorization U b p
    by_cases pm : p ∈ primesTo U
    · rw [if_pos pm] at f
      have e := congrArg (fun x : ℕ => x.factorization p) (Nat.div_mul_cancel hd)
      change (b/h*h).factorization p = b.factorization p at e
      rw [Nat.factorization_mul qp hp.ne',Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (clean p pm),zero_add] at e
      exact f.trans e.symm
    · rw [if_neg pm] at f
      rw [f]
      by_contra pn
      have pp : p.Prime := Nat.prime_of_mem_primeFactors (by simpa only [Nat.support_factorization] using
        (Finsupp.mem_support_iff.mpr (Ne.symm pn) : p ∈ h.factorization.support))
      have hd' : p ∣ h := Nat.dvd_of_mem_primeFactors (by simpa only [Nat.support_factorization] using
        (Finsupp.mem_support_iff.mpr (Ne.symm pn) : p ∈ h.factorization.support))
      exact pm (mem_filter.mpr ⟨mem_range.mpr (by have := smooth p pp hd'; omega),pp⟩)
  · intro hb
    obtain ⟨bw,eq⟩ := mem_filter.mp hb
    simpa only [eq] using capped_saturated_smooth_bank s M U b bw



/-- Finite relative version of (9): the error after summing exact-bank
counts is bounded by the relative factor times the actual source charge. -/
theorem capped_actual_saturated_profile_relative_payment
    (A B : Finset ℕ) (D : Finset (ℕ × ℕ)) (M U h T : ℕ) (z : ℕ → ℝ)
    (um : U ≤ M) (price : ∀ p ∈ primesTo M, 0 ≤ z p)
    (sat : 1 ≤ cappedActualLoad U z h)
    (source : ∀ b ∈ A, 0 < b ∧ cappedAdaptiveSmoothPart U b = h ∧
      (∀ p ∈ primesTo U, ¬p ∣ b/h) ∧ b/h ≤ T*T)
    (target : ∀ b ∈ B, 0 < b ∧ h ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
    (all : ∀ b ∈ A, ∀ u ∈ cappedActualExternalAtoms M U b, cappedActualAtomValue u ≤ T → u ∈ D)
    (labels : ∀ u ∈ D, u.1 ∈ primesTo M)
    (η : ℝ) (ηn : 0 ≤ η)
    (base : (A.card:ℝ) ≤ (B.card:ℝ) + η*(A.card:ℝ))
    (comparison : ∀ u ∈ D,
      let a := ((A.filter (fun b => u ∈ cappedActualExternalAtoms M U b)).card:ℝ)
      let b := ((B.filter (fun b => u ∈ cappedActualExternalAtoms M U b)).card:ℝ)
      a ≤ b + η*a) :
    (∑ b ∈ A, cappedActualLoad M z b) - (∑ b ∈ B, max (cappedActualLoad M z b-1) 0) ≤
      2*A.card + η*(∑ b ∈ A, cappedActualLoad M z b) := by
  classical
  let a (u : ℕ × ℕ) := ((A.filter (fun b => u ∈ cappedActualExternalAtoms M U b)).card:ℝ)
  let r := cappedActualLoad U z h-1
  let P (b : ℕ) := ∑ u ∈ D.filter (fun u => u ∈ cappedActualExternalAtoms M U b),
        cappedActualAtomPrice z u
  have cmp := capped_actual_saturated_profile_payment A B D M U h T z um price sat source
    target all labels (η*(A.card:ℝ)) (fun u => η*a u) base comparison
  have charge : (A.card:ℝ)*r + ∑ b ∈ A, P b ≤ ∑ b ∈ A, cappedActualLoad M z b := by
    calc
      _ = ∑ b ∈ A, (r + P b) := by rw [sum_add_distrib,sum_const,nsmul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        obtain ⟨bp,he,cl,_⟩ := source b hb
        have hd : h ∣ b := he ▸ capped_actual_smooth_dvd U b bp
        have lk := capped_actual_small_external_load M U b z
        rw [capped_actual_profile_small_load M U b h z um bp hd cl] at lk
        have e : P b ≤ (cappedActualExternalAtoms M U b).sum (cappedActualAtomPrice z) :=
          sum_le_sum_of_subset_of_nonneg (fun _ hu => (mem_filter.mp hu).2)
            (fun u hu _ => capped_actual_atom_price_nonneg M b z price u (mem_filter.mp hu).1)
        change cappedActualLoad U z h-1+P b ≤ _
        linarith only [lk,e]
  have errors : ((η*(A.card:ℝ))*r + ∑ u ∈ D, (η*a u)*cappedActualAtomPrice z u) ≤
      η*(∑ b ∈ A, cappedActualLoad M z b) := by
    calc
      _ = η*((A.card:ℝ)*r + ∑ u ∈ D, a u*cappedActualAtomPrice z u) := by
        rw [mul_add,mul_sum]
        simp only [mul_assoc]
      _ ≤ _ := by
        have eq : (∑ u ∈ D, a u*cappedActualAtomPrice z u) = ∑ b ∈ A, P b :=
          capped_actual_external_bank_count_sum A D M U z
        rw [eq]
        exact mul_le_mul_of_nonneg_left charge ηn
  exact cmp.trans (by
    change 2*(A.card:ℝ) + (η*(A.card:ℝ))*r + (∑ u ∈ D, (η*a u)*cappedActualAtomPrice z u) ≤ _
    rw [add_assoc]
    exact add_le_add_left errors _)

/-- Eventual actual one-profile estimate with relative error measured on
its source load. The global adaptive scale belongs to A. -/
theorem capped_saturated_actual_profile_relative
    (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (s h : ℕ) (S : Finset ℕ) (z : ℕ → ℝ),
      0<h → (∀ p : ℕ, p.Prime → p ∣ h → p ≤ cappedAdaptiveU M A) →
      (M:ℝ)^(1/5:ℝ) ≤ (M:ℝ)/h →
      S ⊆ (window 0 M).filter (fun b => cappedAdaptiveSmoothPart (cappedAdaptiveU M A) b=h) →
      (∀ p ∈ primesTo M, 0≤z p) →
      let U := cappedAdaptiveU M A
      1≤cappedActualLoad U z h →
      let B := cappedAdaptiveB M A
      (∑ b ∈ S, cappedActualLoad M z b) -
        (∑ b ∈ cappedActualExactBank s M h U, max (cappedActualLoad M z b-1) 0) ≤
          2*S.card+(ε/B)*(∑ b ∈ S, cappedActualLoad M z b) := by
  classical
  have mt : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp (tendsto_log_atTop.comp mt)
  filter_upwards [capped_saturated_actual_floor_geometry,capped_saturated_actual_relative_bank_at_cutoff ε ep,
    dt.eventually_ge_atTop (1:ℝ)] with M geom cmp d1
  intro A range lower s h S z hp smooth large subset price U sat B
  let N := (M:ℝ)/h
  let H := cappedAdaptiveHStar M A
  let T := ⌊N/H⌋₊
  let D := S.biUnion (fun b => (cappedActualExternalAtoms M U b).filter
    (fun u => cappedActualAtomValue u ≤ T))
  obtain ⟨hu,lu,el,hpos,huH,len,hN,nt,ht⟩ := geom A range lower N large
  have bp : 0<B := zero_lt_one.trans_le (d1.trans (le_max_right _ _))
  have hr : (0:ℝ)<h := Nat.cast_pos.mpr hp
  have src : S ⊆ cappedActualExactBank 0 M h U := by
    rw [capped_saturated_smooth_bank_eq 0 M U h hp smooth]
    exact subset
  have qh : (h.primeFactors \ primesTo U).card ≤ 1 := by
    have q := capped_saturated_label_one_base h U 2 0 hp Nat.prime_two smooth
    simpa only [pow_zero,mul_one] using q
  have sset : ∀ u ∈ D, u.1 ∈ primesTo M ∧ 0 < u.2 ∧ U < u.1 ∧ cappedActualAtomValue u ≤ T := by
    intro u um
    obtain ⟨b,hb,uu⟩ := mem_biUnion.mp um
    obtain ⟨raw,cut⟩ := mem_filter.mp uu
    obtain ⟨at',out⟩ := mem_filter.mp raw
    obtain ⟨pM,he,_⟩ := (mem_cappedActualAtoms M b u).mp at'
    exact ⟨pM,he,out,cut⟩
  have conv (a b : ℝ) (bb : (B-ε)*a≤B*b) : a ≤ b + (ε/B)*a := by
    have e : (b+(ε/B)*a)*B = B*b+ε*a := by field_simp [bp.ne']; ring
    apply le_of_mul_le_mul_right _ bp
    rw [e]
    linarith only [bb]
  refine capped_actual_saturated_profile_relative_payment S (cappedActualExactBank s M h U)
    D M U h T z (by
      have uhM : (U:ℝ) ≤ M := huH.trans (hN.trans (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hp)))
      exact_mod_cast uhM) price sat ?_ ?_ ?_ (fun u hm => (sset u hm).1) (ε/B)
    (div_nonneg ep.le bp.le) (conv _ _ (cmp A range s h hp hu lu el (huH.trans hN) (len.trans hN) qh S src)) ?_
  · intro b hb
    obtain ⟨bw,_,_,clean⟩ := mem_filter.mp (src hb)
    have bb : b≤M := by simpa only [zero_add] using (mem_Ioc.mp bw).2
    have qb : ((b/h:ℕ):ℝ) ≤ N := by
      apply (le_div_iff₀ hr).mpr
      exact_mod_cast (Nat.div_mul_le_self b h).trans bb
    have sz : b/h ≤ T^2 := by exact_mod_cast qb.trans nt
    exact ⟨(mem_Ioc.mp bw).1,(mem_filter.mp (subset hb)).2,clean,by simpa only [pow_two] using sz⟩
  · intro b hb
    obtain ⟨bw,hd,_,clean⟩ := mem_filter.mp hb
    exact ⟨Nat.zero_lt_of_lt (mem_Ioc.mp bw).1,hd,clean⟩
  · intro b hb u uu cut
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨uu,cut⟩⟩
  · intro u hm
    obtain ⟨pM,he,out,cut⟩ := sset u hm
    let v := cappedActualAtomValue u
    let k := h*v
    have pp := (mem_filter.mp pM).2
    have vp : 0<v := pow_pos pp.pos _
    have hl := ht v vp cut
    have e : (M:ℝ)/k = N/v := by unfold k N; rw [Nat.cast_mul,div_div]
    have qk : (k.primeFactors \ primesTo U).card≤1 :=
      capped_saturated_label_one_base h U u.1 u.2 hp pp smooth
    have ss : (S.filter (fun b => u ∈ cappedActualExternalAtoms M U b)) ⊆ cappedActualExactBank 0 M k U := by
      rw [capped_actual_exact_full_atom_eq 0 M h U u hp pM he out smooth]
      intro b hb
      exact mem_filter.mpr ⟨src (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩
    have cc := cmp A range s k (Nat.mul_pos hp vp) hu lu el
      (huH.trans (hl.trans_eq e.symm)) (len.trans (hl.trans_eq e.symm)) qk _ ss
    rw [capped_actual_exact_full_atom_eq s M h U u hp pM he out smooth] at cc
    exact conv _ _ cc


/-- Predecessor §5 (9), on the retained actual saturated source profiles,
with the original full target saturated hinge. -/
theorem capped_actual_saturated_profiles_eventually (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let B := cappedAdaptiveB M A
      let U := cappedAdaptiveU M A
      let R := A.filter (fun a => cappedAdaptiveOmega M a ≤ cappedAdaptiveRankConstant*B ∧
        (cappedAdaptiveSmoothPart U a:ℝ) ≤ exp ((4/5:ℝ)*log (M:ℝ)))
      let AS := R.filter (fun a => 1 ≤ cappedActualLoad U z (cappedAdaptiveSmoothPart U a))
      let BS := (window s M).filter (fun b => 1 ≤ cappedActualLoad U z (cappedAdaptiveSmoothPart U b))
      (∑ b ∈ AS, cappedActualLoad M z b) - (∑ b ∈ BS, max (cappedActualLoad M z b-1) 0) ≤
          2*AS.card + ε*(A.card:ℝ) := by
  classical
  let C := cappedAdaptiveRankConstant
  have cp : 0<C := by
    change 0<8/log (3/2:ℝ)
    exact div_pos (by norm_num) (log_pos (by norm_num))
  let δ := ε/C
  have dp : 0<δ := div_pos ep cp
  have mt : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have dt := tendsto_log_atTop.comp (tendsto_log_atTop.comp mt)
  filter_upwards [capped_saturated_actual_profile_relative δ dp,
    capped_actual_adaptive_source_exceptions 1 zero_lt_one, dt.eventually_ge_atTop (1:ℝ)]
    with M pay retained d1
  intro s A z src ne price range lower B U R AS BS
  let H := AS.image (cappedAdaptiveSmoothPart U)
  let f := cappedAdaptiveSmoothPart U
  let S (h : ℕ) := AS.filter (fun a => f a=h)
  let g (b : ℕ) := max (cappedActualLoad M z b-1) 0
  let Y := (window s M).filter (fun b => f b ∈ H)
  have bp : 0<B := zero_lt_one.trans_le (d1.trans (le_max_right _ _))
  have p := retained s A z src ne price range
  have am : AS ⊆ A := (filter_subset _ _).trans (filter_subset _ _)
  have maps : ∀ a ∈ AS, f a ∈ H := fun a ha => mem_image_of_mem f ha
  have payH (h : ℕ) (hm : h∈H) :
      (∑ b ∈ S h, cappedActualLoad M z b) -
        (∑ b ∈ cappedActualExactBank s M h U, g b) ≤
        2*(S h).card+(δ/B)*(∑ b ∈ S h, cappedActualLoad M z b) := by
    obtain ⟨a,ha,hae⟩ := mem_image.mp hm
    change f a = h at hae
    have ap : 0<a := (mem_Ioc.mp (src (am ha))).1
    have hp : 0<h := hae ▸ Nat.pos_of_dvd_of_pos (capped_actual_smooth_dvd U a ap) ap
    have sm (q : ℕ) (qp : q.Prime) (qd : q∣h) : q≤U := by
      have qd' : q∣f a := by rwa [hae]
      have qpos := qp.factorization_pos_of_dvd
        (Nat.pos_of_dvd_of_pos (capped_actual_smooth_dvd U a ap) ap).ne' qd'
      have qmem : q ∈ primesTo U := by
        by_cases no : q ∈ primesTo U
        · exact no
        · exfalso
          have hf := capped_saturated_smooth_factorization U a q
          rw [if_neg no] at hf
          change (f a).factorization q = 0 at hf
          rw [hf] at qpos
          omega
      exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp qmem).1)
    have large : (M:ℝ)^(1/5:ℝ) ≤ (M:ℝ)/h := hae ▸ (p.2.1 a (mem_filter.mp ha).1).2
    have sat : 1≤cappedActualLoad U z h := hae ▸ (mem_filter.mp ha).2
    have sf : S h ⊆ (window 0 M).filter (fun b => f b=h) := by
      intro b hb
      exact mem_filter.mpr ⟨src (am (mem_filter.mp hb).1),(mem_filter.mp hb).2⟩
    exact pay A range lower s h (S h) z hp sm large sf (fun q hq => (price q hq).1) sat
  have ysub : Y ⊆ BS := by
    intro b hb
    obtain ⟨bw,mem⟩ := mem_filter.mp hb
    obtain ⟨a,ha,hae⟩ := mem_image.mp mem
    change f a = f b at hae
    have ht : 1 ≤ cappedActualLoad U z (f a) := (mem_filter.mp ha).2
    rw [hae] at ht
    exact mem_filter.mpr ⟨bw,ht⟩
  have Bbanks : (∑ h ∈ H, ∑ b ∈ cappedActualExactBank s M h U, g b) = ∑ b ∈ Y, g b := by
    rw [← sum_fiberwise_of_maps_to (s := Y) (t := H) (g := f)
      (fun a ha => (mem_filter.mp ha).2) g]
    apply sum_congr rfl
    intro h hm
    obtain ⟨a,ha,hae⟩ := mem_image.mp hm
    change f a = h at hae
    have ap : 0<a := (mem_Ioc.mp (src (am ha))).1
    have hp : 0<h := hae ▸ Nat.pos_of_dvd_of_pos (capped_actual_smooth_dvd U a ap) ap
    have sm (q : ℕ) (qp : q.Prime) (qd : q∣h) : q≤U := by
      have qd' : q∣f a := by rwa [hae]
      have qpos := qp.factorization_pos_of_dvd
        (Nat.pos_of_dvd_of_pos (capped_actual_smooth_dvd U a ap) ap).ne' qd'
      have qmem : q ∈ primesTo U := by
        by_cases no : q ∈ primesTo U
        · exact no
        · exfalso
          have hf := capped_saturated_smooth_factorization U a q
          rw [if_neg no] at hf
          change (f a).factorization q = 0 at hf
          rw [hf] at qpos
          omega
      exact Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp qmem).1)
    rw [capped_saturated_smooth_bank_eq s M U h hp sm]
    congr 1
    ext b
    change b ∈ (window s M).filter (fun b => f b=h) ↔ b ∈ Y.filter (fun b => f b=h)
    simp only [Y,mem_filter]
    constructor
    · rintro ⟨bw,eq⟩
      exact ⟨⟨bw,eq ▸ hm⟩,eq⟩
    · rintro ⟨⟨bw,_⟩,eq⟩
      exact ⟨bw,eq⟩
  have Abanks := sum_fiberwise_of_maps_to (s := AS) (t := H) maps (cappedActualLoad M z)
  have count := sum_fiberwise_of_maps_to (s := AS) (t := H) maps (fun _ => (1:ℝ))
  have count' : (∑ h ∈ H, ((S h).card:ℝ)) = AS.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using count
  have ss := sum_le_sum (s := H) (fun h hm => payH h hm)
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum] at ss
  change (∑ h ∈ H, ∑ b ∈ S h, cappedActualLoad M z b) -
    (∑ h ∈ H, ∑ b ∈ cappedActualExactBank s M h U, g b) ≤
      2*(∑ h ∈ H, ((S h).card:ℝ)) + (δ/B)*(∑ h ∈ H, ∑ b ∈ S h, cappedActualLoad M z b) at ss
  rw [Bbanks,count',show (∑ h ∈ H, ∑ b ∈ S h, cappedActualLoad M z b) =
    ∑ b ∈ AS, cappedActualLoad M z b from Abanks] at ss
  have py : (∑ b ∈ Y, g b) ≤ ∑ b ∈ BS, g b :=
    sum_le_sum_of_subset_of_nonneg ysub (fun _ _ _ => le_max_right _ _)
  have aCost : (∑ b ∈ AS, cappedActualLoad M z b) ≤ C*(A.card:ℝ)*B := by
    refine (sum_le_sum_of_subset_of_nonneg am ?_).trans p.2.2.1
    intro b _ _
    rw [← capped_actual_atom_load]
    exact sum_nonneg (capped_actual_atom_price_nonneg M b z (fun q hq => (price q hq).1))
  have budget := mul_le_mul_of_nonneg_left aCost (div_nonneg dp.le bp.le)
  have eq : (δ/B)*(C*(A.card:ℝ)*B)=ε*(A.card:ℝ) := by
    dsimp [δ]
    field_simp [bp.ne',cp.ne'] <;> ring
  rw [eq] at budget
  change (∑ b ∈ AS, cappedActualLoad M z b) - (∑ b ∈ BS, g b) ≤ _
  exact (sub_le_sub_left py _).trans (ss.trans (add_le_add_left budget _))
end
end Erdos708
