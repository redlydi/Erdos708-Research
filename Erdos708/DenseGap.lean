import Erdos708.DenseMass
import Erdos708.Overlap
import Erdos708.DenseRounding

namespace Erdos708
open Finset Filter

/-- The real-variable contradiction in the near-saturation lemma. The
two small count errors may be controlled by the same tolerance. -/
private theorem scalar_gap (c : ℝ) (hc : c < 1) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ ∀ S U T e f : ℝ, 0 ≤ e → e ≤ d → f ≤ d →
      S ≤ U+T+c → (4*(1-d)-3)*S ≤ 1+4*(1-d)*e →
      let E := S+S^2-4*(1-d)*(S-e)+2
      T ≤ Real.sqrt E →
      (max (U-3*Real.sqrt E) 0)^3 ≤ Real.sqrt ((S^4+6*S^3+7*S^2+S)*E)+f →
      S ≤ 1-d := by
  classical
  by_contra bad
  dsimp only at bad
  push_neg at bad
  let d := fun n : ℕ => 1/((n:ℝ)+2)
  have dp (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have dl (n : ℕ) : d n < 1 := by
    dsimp [d]
    exact (div_lt_one (by positivity : 0 < (n:ℝ)+2)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  choose S U T e f h using fun n => bad (d n) (dp n) (dl n)
  have hd : Tendsto d atTop (nhds 0) :=
    (show Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop from tendsto_atTop_mono
      (fun _ => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop).const_div_atTop 1
  have he : Tendsto e atTop (nhds 0) := tendsto_const_nhds.squeeze hd
    (fun n => (h n).1) (fun n => (h n).2.1)
  have ht : Tendsto (fun n => 1-d n) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub hd
  have coeff : Tendsto (fun n => 4*(1-d n)-3) atTop (nhds 1) := by
    have hv := (ht.const_mul 4).sub_const 3
    norm_num at hv
    exact hv
  have top : Tendsto (fun n => 1+4*(1-d n)*e n) atTop (nhds 1) := by
    simpa using (((ht.const_mul 4).mul he).const_add 1)
  have hs : Tendsto S atTop (nhds 1) := by
    have u := top.div coeff one_ne_zero
    rw [div_one] at u
    refine ht.squeeze' u (Eventually.of_forall fun i => (h i).2.2.2.2.2.2.2.le) ?_
    filter_upwards [coeff.eventually_const_lt zero_lt_one] with i hi
    exact (le_div_iff₀ hi).mpr (by rw [mul_comm]; exact (h i).2.2.2.2.1)
  let E := fun n => S n+(S n)^2-4*(1-d n)*(S n-e n)+2
  have hE : Tendsto E atTop (nhds 0) := by
    have hz := ((hs.add (hs.pow 2)).sub ((ht.const_mul 4).mul (hs.sub he))).add_const 2
    norm_num at hz
    exact hz
  have rt : Tendsto (fun n => Real.sqrt (E n)) atTop (nhds 0) := by simpa using hE.sqrt
  have fourth := (((hs.pow 4).add ((hs.pow 3).const_mul 6)).add ((hs.pow 2).const_mul 7)).add hs
  have van := (fourth.mul hE).sqrt.add hd
  simp only [mul_zero,Real.sqrt_zero,zero_add] at van
  let a := (1-c)/6
  have ap : 0 < a := by dsimp [a]; linarith
  obtain ⟨i,hi,ri,vi⟩ := ((hs.eventually_const_lt (show 1-a < 1 by linarith)).and
    ((rt.eventually_lt_const ap).and (van.eventually_lt_const (pow_pos ap 3)))).exists
  obtain ⟨_,_,fi,split,_,ti,ui,_⟩ := h i
  change T i ≤ Real.sqrt (E i) at ti
  have lower : a ≤ U i-3*Real.sqrt (E i) := by dsimp [a] at hi ri ⊢; linarith
  have hh := (pow_le_pow_left₀ ap.le (lower.trans (le_max_left _ 0)) 3).trans ui
  exact (not_le_of_gt vi) (hh.trans (add_le_add_left fi _))


private theorem small_count (d : ℝ) (hd : 0 < d) :
    ∀ᶠ M : ℕ in atTop, ∀ U : Finset ℕ, (∀ q ∈ U, 0 < q ∧ q^5 ≤ M) →
      (U.card:ℝ)^3/M ≤ d := by
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).const_div_atTop ((1/d)^3)
  filter_upwards [eventually_gt_atTop 0,h.eventually_lt_const hd] with M mp last
  intro U hu
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  by_cases e : (U.card:ℝ) ≤ 1/d
  · exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) e 3) mr.le).trans last.le
  have big := (div_lt_iff₀ hd).mp (lt_of_not_ge e)
  have un : U.Nonempty := by
    by_contra ne
    rw [not_nonempty_iff_eq_empty.mp ne] at big
    norm_num at big
  have card : U.card ≤ U.max' un := by
    have sub : U ⊆ Icc 1 (U.max' un) := fun q hq => mem_Icc.mpr ⟨(hu q hq).1,le_max' U q hq⟩
    simpa using card_le_card sub
  have maxp := hu _ (max'_mem U un)
  have fourth : (U.card:ℝ)^4 ≤ M := by
    exact_mod_cast (Nat.pow_le_pow_left card 4).trans
      ((Nat.pow_le_pow_right maxp.1 (by decide : 4 ≤ 5)).trans maxp.2)
  apply (div_le_iff₀ mr).mpr
  calc
    _ ≤ (U.card:ℝ)^3 * (U.card*d) := le_mul_of_one_le_right (by positivity) big.le
    _ = d * (U.card:ℝ)^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left fourth hd.le

theorem prime_count_sublinear (d : ℝ) (hd : 0 < d) :
    ∀ᶠ M : ℕ in atTop, ((primesTo M).card:ℝ)/M ≤ d := by
  have h := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop
    (6+2*Real.log 4)
  filter_upwards [eventually_gt_atTop 1,h.eventually_lt_const hd] with M hm bound
  have mr : (1:ℝ) < M := by exact_mod_cast hm
  have lp := Real.log_pos mr
  change (6+2*Real.log 4)/Real.log M < d at bound
  rw [div_le_iff₀ (zero_lt_one.trans mr)]
  apply le_of_mul_le_mul_right _ lp
  have b := mul_le_mul_of_nonneg_right ((div_lt_iff₀ lp).mp bound).le
    (Nat.cast_nonneg (α := ℝ) M)
  linarith only [b,lp,prime_count_log_bound M hm]

/-- Uniform saturation gap conditional only on the middle-band mass
bound. The exceptional ranges are cut out by exact integer powers. -/
theorem saturation_gap_of_middle_band (c : ℝ) (hc : c < 1) :
    ∃ t ρ : ℝ, 0 < t ∧ t < 1 ∧ 0 < ρ ∧
    ∀ᶠ M : ℕ in atTop, ∀ (A Q : Finset ℕ),
      A ⊆ window 0 M → 2*A.card ≤ M →
      (∀ q ∈ Q, 1 < q ∧ q ≤ M) →
      (∀ q ∈ Q, ∀ p ∈ Q, q ≠ p → Nat.Coprime q p) →
      (∀ q ∈ Q, t*(countLevel (window 0 M) q : ℝ) ≤ countLevel A q) →
      reciprocalMass (Q.filter (fun q => q^2 ≤ M ∧ M < q^5)) ≤ c →
      reciprocalMass Q ≤ 1-ρ := by
  obtain ⟨d,hd,dl,gap⟩ := scalar_gap c hc
  refine ⟨1-d,d,sub_pos.mpr dl,by linarith,hd,?_⟩
  filter_upwards [prime_count_sublinear d hd,small_count d hd,eventually_gt_atTop 0]
    with M primes lower mp
  intro A Q bank half bounds cop sat middle
  have pos (q : ℕ) (hq : q ∈ Q) := zero_lt_one.trans (bounds q hq).1
  have count : Q.card ≤ (primesTo M).card := by
    apply card_le_card_of_injOn Nat.minFac
    · intro q hq
      exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_of_dvd (pos q hq) (Nat.minFac_dvd q)).trans (bounds q hq).2)),
        Nat.minFac_prime (bounds q hq).1.ne'⟩
    · intro q hq p hp eq
      by_contra ne
      have dv : q.minFac ∣ q.gcd p := Nat.dvd_gcd (Nat.minFac_dvd q) (eq.symm ▸ Nat.minFac_dvd p)
      rw [show q.gcd p = 1 from cop q hq p hp ne] at dv
      exact (Nat.minFac_prime (bounds q hq).1.ne').ne_one (Nat.eq_one_of_dvd_one dv)
  let T := Q.filter (fun q => M < q^2)
  let U := (Q \ T).filter (fun q => q^5 ≤ M)
  have sub : T ⊆ Q := filter_subset _ _
  have us : U ⊆ Q \ T := filter_subset _ _
  have large (q : ℕ) (hq : q ∈ T) (p : ℕ) (hp : p ∈ T) (_ : q ≠ p) : M < q*p := by
    rcases le_total q p with h|h
    · exact (mem_filter.mp hq).2.trans_le (by rw [sq]; exact Nat.mul_le_mul_left _ h)
    · exact (mem_filter.mp hp).2.trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ h)
  have split : reciprocalMass Q ≤ reciprocalMass U + reciprocalMass T + c := by
    have eq : (Q \ T) \ U = Q.filter (fun q => q^2 ≤ M ∧ M < q^5) := by
      ext q
      simp only [T,U,mem_sdiff,mem_filter,not_and,not_lt,not_le]
      tauto
    have e1 := sum_sdiff (f := fun q : ℕ => (1:ℝ)/q) sub
    have e2 := sum_sdiff (f := fun q : ℕ => (1:ℝ)/q) us
    rw [eq] at e2
    unfold reciprocalMass at middle ⊢
    linarith only [e1,e2,middle]
  have ht := (sub_pos.mpr dl).le
  have tails := saturation_tail_bounds M Q T U A mp sub us pos cop large bank half (1-d) ht sat
  exact gap _ _ _ _ _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr count) (Nat.cast_nonneg _)).trans primes)
    (lower U fun q hq => ⟨pos q (mem_sdiff.mp (us hq)).1,(mem_filter.mp hq).2⟩)
    split (saturated_mass_upper M Q A mp pos cop bank half (1-d) ht sat) tails.1 tails.2

private theorem level_remainder (d : ℝ) (hd : 0 < d) :
    ∀ᶠ M : ℕ in atTop, (M.sqrt:ℝ)*Nat.log 2 M ≤ d*M := by
  have l2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let u := 4/(d*Real.log 2)
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((u^2)^2))] with M mp big
  have root : u ≤ Real.sqrt (Real.sqrt M) :=
    Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le big)
  have mr : (0:ℝ) < M := by exact_mod_cast mp
  have h := Real.log_le_log (by positivity : (0:ℝ) < 2^Nat.log 2 M)
    (show (2:ℝ)^Nat.log 2 M ≤ M by exact_mod_cast Nat.pow_log_le_self 2 mp.ne')
  rw [Real.log_pow] at h
  have r := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr mr))
  rw [Real.log_sqrt (Real.sqrt_nonneg _),Real.log_sqrt mr.le] at r
  have main := mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hd l2)).mp root)
    (Real.sqrt_nonneg (Real.sqrt M))
  rw [mul_right_comm (Real.sqrt (Real.sqrt M)) (d*Real.log 2), ← sq, Real.sq_sqrt (Real.sqrt_nonneg _)] at main
  have le : (Nat.log 2 M:ℝ) ≤ d * Real.sqrt M := by
    apply le_of_mul_le_mul_right _ l2
    linarith only [h,r,main]
  have sqle : (M.sqrt : ℝ) ≤ Real.sqrt M :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast (show M.sqrt^2 ≤ M by simpa [sq] using Nat.sqrt_le M))
  refine (mul_le_mul sqle le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [mul_left_comm,← sq,Real.sq_sqrt mr.le]

/-- Only the arithmetic middle band from §1. No saturation assumption,
choice of source, density parameter, or shift enters this statement. -/
def PrimePowerMiddleBand : Prop :=
  ∃ c : ℝ, c < 1 ∧ ∀ᶠ M : ℕ in atTop, ∀ Q : Finset ℕ,
    (∀ q ∈ Q, (∃ p j : ℕ, p.Prime ∧ 0 < j ∧ q = p^j) ∧ q^2 ≤ M ∧ M < q^5) →
    reciprocalMass Q ≤ c

/-- Uniform near-saturation lemma for prime powers with distinct bases,
conditional on the arithmetic middle-band estimate alone. -/
theorem near_saturation_of_band (band : PrimePowerMiddleBand) :
    ∃ t ρ : ℝ, 0 < t ∧ t < 1 ∧ 0 < ρ ∧ ∀ᶠ M : ℕ in atTop, ∀ (A Q : Finset ℕ),
      A ⊆ window 0 M → 2*A.card ≤ M →
      (∀ q ∈ Q, (∃ p j : ℕ, p.Prime ∧ 0 < j ∧ q = p^j) ∧ q ≤ M) →
      (∀ q ∈ Q, ∀ p ∈ Q, q ≠ p → Nat.Coprime q p) →
      (∀ q ∈ Q, t*((M/q:ℕ):ℝ) < countLevel A q) →
      reciprocalMass Q ≤ 1-ρ := by
  obtain ⟨c,hc,lim⟩ := band
  obtain ⟨t,ρ,t0,t1,rp,h⟩ := saturation_gap_of_middle_band c hc
  refine ⟨t,ρ,t0,t1,rp,?_⟩
  filter_upwards [h,lim] with M gap bound
  intro A Q bank half pp cop sat
  have b (q : ℕ) (hq : q ∈ Q) : 1 < q ∧ q ≤ M := by
    obtain ⟨⟨p,j,hp,hj,rfl⟩,cap⟩ := pp q hq
    exact ⟨Nat.one_lt_pow hj.ne' hp.one_lt,cap⟩
  refine gap A Q bank half b cop ?_ (bound _ ?_)
  · intro q hq
    have eq : countLevel (window 0 M) q = M/q := by
      simp [countLevel_window _ _ _ (zero_lt_one.trans (b q hq).1)]
    rw [eq]
    exact (sat q hq).le
  · intro q hq
    exact ⟨(pp q (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩

/-- Strict dense extension reduced to the middle band. In particular the
loss from rounding and the final choice of the density constant are uniform. -/
theorem strict_dense_of_band (band : PrimePowerMiddleBand) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ),
      N ≤ A.card → (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (M:ℝ) ≤ (2+c)*A.card → H M A (window s M) ≤ 2*A.card := by
  obtain ⟨t,ρ,t0,t1,rp,lim⟩ := near_saturation_of_band band
  let c := (1-t)*ρ
  have cp : 0 < c := mul_pos (sub_pos.mpr t1) rp
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.and ((prime_count_sublinear (c/8)
    (by positivity)).and ((level_remainder (c/4) (by positivity)).and (eventually_gt_atTop 0))))
  refine ⟨c,cp,N,?_⟩
  intro A M s hn bounds upper
  rcases le_total M (2*A.card) with low|half
  · exact (H_le_window_length s bounds).trans low
  obtain ⟨gap,pr,rem,mp⟩ := hN M (by omega)
  let P := (primesTo M).filter (fun p => (saturatedExponents A M p t).Nonempty)
  let d := firstSaturatedPower A M t
  have data (p : ℕ) (hp : p ∈ P) :
      p.Prime ∧ (∃ j : ℕ, 0 < j ∧ d p = p^j) ∧ d p ≤ M ∧
        t*((M/d p:ℕ):ℝ) < countLevel A (d p) := by
    obtain ⟨prm,ne⟩ := mem_filter.mp hp
    have h := mem_filter.mp (min'_mem (saturatedExponents A M p t) ne)
    have hj := mem_filter.mp h.1
    simp only [d,firstSaturatedPower,dif_pos ne]
    exact ⟨(mem_filter.mp prm).2,⟨_,(mem_Icc.mp hj.1).1,rfl⟩,hj.2,h.2⟩
  have pair (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) (ne : p ≠ q) :
      Nat.Coprime (d p) (d q) := by
    obtain ⟨pp,⟨j,_,ej⟩,_⟩ := data p hp
    obtain ⟨pq,⟨k,_,ek⟩,_⟩ := data q hq
    rw [ej,ek]
    exact ((Nat.coprime_primes pp pq).mpr ne).pow j k
  have inj : Set.InjOn d P := by
    intro p hp q hq eq
    by_contra ne
    obtain ⟨pp,⟨j,jp,ej⟩,_⟩ := data p hp
    exact (Nat.one_lt_pow jp.ne' pp.one_lt).ne'
      (ej.symm.trans ((pair p hp q hq ne).eq_one_of_dvd (dvd_of_eq eq)))
  have g : reciprocalMass (P.image d) ≤ 1-ρ := by
    apply gap A _ _ half
    · rintro _ h
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      obtain ⟨pp,⟨j,jp,ej⟩,cap,_⟩ := data p hp
      exact ⟨⟨p,j,pp,jp,ej⟩,cap⟩
    · intro i hi j hj ne
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hj
      exact pair p hp q hq (fun e => ne (congrArg d e))
    · intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      exact (data p hp).2.2.2
    · intro i hi
      simpa [window] using bounds i hi
  rw [reciprocalMass,sum_image inj] at g
  have h := H_le_dense_of_reciprocal_gap A M s t ρ mp bounds t0.le t1.le g
  have pc := (div_le_iff₀ (by exact_mod_cast mp : (0:ℝ) < M)).mp pr
  have hf : 2*(A.card:ℝ) ≤ M := by exact_mod_cast half
  have fin : (H M A (window s M):ℝ) ≤ 2*A.card := by
    change _ ≤ (1-c)*M + _ + _ at h
    linarith only [h,pc,rem,upper,mul_le_mul_of_nonneg_left hf cp.le]
  exact_mod_cast fin

end Erdos708
