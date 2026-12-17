import Erdos708.Deficit
import Erdos708.DivisorGrowth
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Erdos708
open Finset
open scoped Classical
noncomputable section

/-- An exponent vector labels a profile directly, without choosing an
auxiliary alphabet of small primes to encode it by a single integer. -/
def intervalProfile (S : Finset ℕ) (a p : ℕ) : ℕ :=
  if p ∈ S then a.factorization p else 0

def intervalProfileLoss (S : Finset ℕ) (M s : ℕ) : ℕ :=
  ∑ v ∈ (window 0 M).image (intervalProfile S),
    (((window 0 M).filter (fun a => intervalProfile S a = v)).card -
     ((window s M).filter (fun a => intervalProfile S a = v)).card)

set_option maxHeartbeats 2000000 in
private theorem match_profiles (A S : Finset ℕ) (M s : ℕ) (inside : A ⊆ window 0 M) :
    ∃ F ⊆ window s M, F.card ≤ A.card ∧ A.card - F.card ≤ intervalProfileLoss S M s ∧
      ∀ p ∈ S, p.Prime → ∀ j : ℕ, countLevel A (p^j) ≤ countLevel F (p^j) + (A.card-F.card) := by
  let g := intervalProfile S
  let V := (window 0 M).image g
  let X := fun v => A.filter (fun a => g a = v)
  let Y := fun v => (window s M).filter (fun b => g b = v)
  have select (v : ℕ → ℕ) : ∃ E ⊆ Y v, E.card = min (X v).card (Y v).card :=
    exists_subset_card_eq (min_le_right _ _)
  choose E sub size using select
  let F := V.biUnion E
  have mem (v : ℕ → ℕ) (b : ℕ) (hb : b ∈ E v) : b ∈ window s M ∧ g b = v :=
    mem_filter.mp (sub v hb)
  have dis : (↑V : Set (ℕ → ℕ)).PairwiseDisjoint E := by
    intro v _ w _ ne
    apply disjoint_left.mpr
    intro b hv hw
    exact ne ((mem v b hv).2.symm.trans (mem w b hw).2)
  have maps : A.toSet.MapsTo g V := fun a ha => mem_image_of_mem g (inside ha)
  have ac : A.card = ∑ v ∈ V, (X v).card := card_eq_sum_card_fiberwise maps
  have fc : F.card = ∑ v ∈ V, (E v).card := card_biUnion dis
  have le : F.card ≤ A.card := by
    rw [fc,ac]
    exact sum_le_sum (fun v _ => (size v).le.trans (min_le_left _ _))
  refine ⟨F,?_,le,?_,?_⟩
  · intro b hb
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp hb
    exact (mem v b hv).1
  · apply Nat.sub_le_iff_le_add'.mpr
    rw [ac,fc]
    unfold intervalProfileLoss
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have h : (X v).card ≤ ((window 0 M).filter (fun a => g a = v)).card :=
      card_le_card (filter_subset_filter _ inside)
    rw [size]
    change (X v).card ≤ min (X v).card (Y v).card +
      (((window 0 M).filter (fun a => g a = v)).card - (Y v).card)
    omega
  intro p hp pp j
  let bad := fun a : ℕ => ¬p^j ∣ a
  have cmp : (F.filter bad).card ≤ (A.filter bad).card := by
    have both : (A.filter bad).toSet.MapsTo g V :=
      fun a ha => maps (mem_filter.mp ha).1
    unfold F
    rw [filter_biUnion,card_biUnion (show (↑V : Set (ℕ → ℕ)).PairwiseDisjoint
      (fun v => (E v).filter bad) from fun i hi k hk ne =>
        (dis hi hk ne).mono (filter_subset _ _) (filter_subset _ _)),
      card_eq_sum_card_fiberwise both]
    apply sum_le_sum
    intro v _
    by_cases ne : ((E v).filter bad).Nonempty
    swap
    · simp [not_nonempty_iff_eq_empty.mp ne]
    obtain ⟨b,hb⟩ := ne
    obtain ⟨eb,nd⟩ := mem_filter.mp hb
    obtain ⟨bi,bv⟩ := mem v b eb
    refine (card_filter_le _ _).trans ((size v).le.trans ((min_le_left _ _).trans (card_le_card ?_)))
    intro a ha
    obtain ⟨aa,av⟩ := mem_filter.mp ha
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨aa,?_⟩,av⟩
    intro dv
    have eq := congrFun (av.trans bv.symm) p
    simp only [g,intervalProfile,if_pos hp] at eq
    apply nd
    rw [pp.pow_dvd_iff_le_factorization (Nat.zero_lt_of_lt (mem_Ioc.mp bi).1).ne',← eq]
    exact (pp.pow_dvd_iff_le_factorization (mem_Ioc.mp (inside aa)).1.ne').mp dv
  have a := filter_card_add_filter_neg_card_eq_card (s := A) (p := fun b => p^j ∣ b)
  have b := filter_card_add_filter_neg_card_eq_card (s := F) (p := fun b => p^j ∣ b)
  unfold countLevel
  dsimp [bad] at cmp
  omega

set_option maxHeartbeats 2000000 in
/-- Interval transport §5, Theorem 6. Active rows are exactly those with
a nontrivial S-part. The support outside S counts distinct residual primes. -/
theorem tau_le_profile_transport (A S : Finset ℕ) (M s : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    tau A (window s M) ≤
      (A.filter (fun a => (a.primeFactors ∩ S).Nonempty)).card +
      (∑ a ∈ A, (a.primeFactors \ S).card) + (S.card-1)*intervalProfileLoss S M s := by
  let U := A.filter (fun a => (a.primeFactors ∩ S).Nonempty)
  have inside : U ⊆ window 0 M := by
    intro a ha
    simpa [window] using bounds a (mem_filter.mp ha).1
  obtain ⟨F,sub,fc,loss,matchP⟩ := match_profiles U S M s inside
  let n := U.card-F.card
  let P := primesTo M
  let out := fun p => (A.filter (fun a => p ∈ a.primeFactors \ S)).card
  have step (p : ℕ) (hp : p ∈ P) :
      (exponentsTo M p).sup (fun j => countLevel A (p^j) - countLevel F (p^j)) ≤
      out p + (if p ∈ S then n else 0) := by
    have pp := (mem_filter.mp hp).2
    apply Finset.sup_le
    intro j hj
    have jp : 1 ≤ j := (mem_Icc.mp (mem_filter.mp hj).1).1
    have dvd (a : ℕ) (ha : a ∈ A.filter (p^j ∣ ·)) : p ∈ a.primeFactors := by
      obtain ⟨aa,dv⟩ := mem_filter.mp ha
      exact Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by omega : j ≠ 0)).trans dv,
        (bounds a aa).1.ne'⟩
    by_cases ps : p ∈ S
    · have src : countLevel A (p^j) ≤ countLevel U (p^j) := by
        apply card_le_card
        intro a ha
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ha).1,
          ⟨p,mem_inter.mpr ⟨dvd a ha,ps⟩⟩⟩,(mem_filter.mp ha).2⟩
      rw [if_pos ps]
      exact le_trans (Nat.sub_le_iff_le_add'.mpr (src.trans (matchP p ps pp j))) (Nat.le_add_left _ _)
    · have src : countLevel A (p^j) ≤ out p := by
        apply card_le_card
        intro a ha
        exact mem_filter.mpr ⟨(mem_filter.mp ha).1,mem_sdiff.mpr ⟨dvd a ha,ps⟩⟩
      exact (Nat.sub_le _ _).trans (src.trans (Nat.le_add_right _ _))
  have ext : ∑ p ∈ P, out p ≤ ∑ a ∈ A, (a.primeFactors \ S).card := by
    calc
      _ = ∑ p ∈ P, ∑ a ∈ A, if p ∈ a.primeFactors \ S then 1 else 0 := by simp [out]
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro a _
        rw [← sum_filter]
        simp only [sum_const,smul_eq_mul,mul_one]
        exact card_le_card (fun p hp => (mem_filter.mp hp).2)
  have inner : (∑ p ∈ P, if p ∈ S then n else 0) ≤ S.card*n := by
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_le_card (fun p hp => (mem_filter.mp hp).2))
  have cost : F.card + S.card*n ≤ U.card + (S.card-1)*intervalProfileLoss S M s := by
    have h := Nat.mul_le_mul_left (S.card-1) (show n ≤ intervalProfileLoss S M s from loss)
    have u : F.card+n = U.card := Nat.add_sub_of_le fc
    have v := Nat.mul_le_mul_right n (show S.card ≤ (S.card-1)+1 by omega)
    rw [add_mul,one_mul] at v
    omega
  have l := sum_le_sum step
  rw [sum_add_distrib] at l
  refine (tau_le_deficit_cost M s bounds sub).trans ?_
  change F.card + (∑ p ∈ P, _) ≤ U.card + _ + _
  omega


/-- Actual S-smooth divisors below the truncation threshold. This avoids
coding profiles by a separate alphabet of initial primes. -/
def profileSmoothPrefix (S : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (Icc 1 M).filter (fun d => d.primeFactors ⊆ S)

/-- Every minimal extension across the cutoff is a small smooth divisor
times one prime from S. The values of the primes may be arbitrarily large. -/
def profileSmoothBoundary (S : Finset ℕ) (M : ℕ) : Finset ℕ :=
  (((profileSmoothPrefix S M) ×ˢ S).image (fun z : ℕ × ℕ => z.1*z.2)).filter (fun m => M<m)

/-- The boundary certificate in Theorem 5, directly on the actual
prime factors, without a bound on the largest prime in S. -/
theorem profile_boundary_extension (S : Finset ℕ) (M v d : ℕ)
    (vp : 0<v) (smooth : v.primeFactors ⊆ S)
    (dv : d∣v) (small : d≤M) (large : M<v) :
    ∃ m ∈ profileSmoothBoundary S M, d∣m ∧ m∣v := by
  classical
  let D := v.divisors.filter (fun k => d∣k ∧ k≤M)
  have ne : D.Nonempty := ⟨d,mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨dv,vp.ne'⟩,dvd_refl _,small⟩⟩
  let k := D.max' ne
  have hk := max'_mem D ne
  obtain ⟨kv,dk,km⟩ := mem_filter.mp hk
  have kdv : k∣v := (Nat.mem_divisors.mp kv).1
  have kp : 0<k := Nat.pos_of_dvd_of_pos kdv vp
  have eq : v/k*k=v := Nat.div_mul_cancel kdv
  have qgt : 1<v/k := by
    apply lt_of_not_ge
    intro h
    have h' := Nat.mul_le_mul_right k h
    rw [eq,one_mul] at h'
    omega
  let p := (v/k).minFac
  have pp : p.Prime := Nat.minFac_prime (by omega : v/k≠1)
  have pq : p∣v/k := Nat.minFac_dvd _
  obtain ⟨r,hr⟩ := pq
  have mdv : k*p∣v := by
    refine ⟨r,?_⟩
    calc
      v = (v/k)*k := eq.symm
      _ = k*p*r := by rw [hr]; ring
  have ps : p∈S := smooth (Nat.mem_primeFactors.mpr
    ⟨pp,(dvd_mul_left p k).trans mdv,vp.ne'⟩)
  have ks : k ∈ profileSmoothPrefix S M := by
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨kp,km⟩,?_⟩
    intro q hq
    obtain ⟨qp,qd,_⟩ := Nat.mem_primeFactors.mp hq
    exact smooth (Nat.mem_primeFactors.mpr ⟨qp,qd.trans kdv,vp.ne'⟩)
  have gt : k<k*p := by
    have h := Nat.mul_le_mul_left k pp.two_le
    have hp' : 0<k := kp
    omega
  have cross : M<k*p := by
    apply lt_of_not_ge
    intro h
    have member : k*p∈D := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨mdv,vp.ne'⟩,dk.trans (dvd_mul_right k p),h⟩
    have le := le_max' D (k*p) member
    omega
  exact ⟨k*p,mem_filter.mpr ⟨mem_image.mpr ⟨(k,p),mem_product.mpr ⟨ks,ps⟩,rfl⟩,cross⟩,
    dk.trans (dvd_mul_right k p),mdv⟩

/-- The entire boundary contains at most s times as many moduli as the
small smooth-divisor set. In particular no largest-prime factor enters
the count, even if primes in S exceed the interval length. -/
theorem profile_boundary_card (S : Finset ℕ) (M : ℕ) :
    (profileSmoothBoundary S M).card ≤ (profileSmoothPrefix S M).card*S.card := by
  classical
  unfold profileSmoothBoundary
  calc
    _ ≤ (((profileSmoothPrefix S M) ×ˢ S).image (fun z : ℕ × ℕ => z.1*z.2)).card :=
      card_filter_le _ _
    _ ≤ ((profileSmoothPrefix S M) ×ˢ S).card := card_image_le
    _ = _ := card_product _ _


/-- Finite Rankin bound for the actual smooth-prefix set, with no upper
bound on the primes in S. The finite geometric sums can be replaced by
their infinite bounds, uniformly in S. -/
theorem profile_smooth_rankin (S : Finset ℕ) (M : ℕ) (σ : ℝ)
    (mp : 0<M) (sp : 0<σ) (prime : ∀ p∈S, p.Prime) :
    ((profileSmoothPrefix S M).card:ℝ) ≤
      (M:ℝ)^σ * ∏ p∈S, (1-(p:ℝ)^(-σ))⁻¹ := by
  classical
  let D := profileSmoothPrefix S M
  let w := fun p : ℕ => (p:ℝ)^(-σ)
  let F := fun (k : ∀ p∈S, ℕ) => ∏ p ∈ S.attach, p.val^k p.val p.property
  let K := S.pi (fun _ => range (M+1))
  have wp (p : ℕ) (hp : p∈S) : 0<w p :=
    Real.rpow_pos_of_pos (by exact_mod_cast (prime p hp).pos) _
  have wlt (p : ℕ) (hp : p∈S) : w p<1 := by
    have pp : (1:ℝ)<p := by exact_mod_cast (prime p hp).one_lt
    dsimp [w]
    rw [Real.rpow_neg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow pp sp)
  have product (n : ℕ) (hn : n∈D) :
      ∏ p∈S, p^n.factorization p = n := by
    obtain ⟨inM,smooth⟩ := mem_filter.mp hn
    have np := (mem_Icc.mp inM).1
    calc
      _ = ∏ p∈n.primeFactors, p^n.factorization p := by
        symm
        apply prod_subset smooth
        intro p _ hp
        have z : n.factorization p=0 := by
          by_contra nz
          exact hp (by simpa [Nat.support_factorization] using
            (Finsupp.mem_support_iff.mpr nz : p∈n.factorization.support))
        simp [z]
      _ = _ := Nat.factorization_prod_pow_eq_self (by omega)
  have sub : D⊆K.image F := by
    intro n hn
    obtain ⟨inM,_⟩ := mem_filter.mp hn
    have np : 0<n := (mem_Icc.mp inM).1
    have nm := (mem_Icc.mp inM).2
    let k : ∀ p∈S, ℕ := fun p _ => n.factorization p
    have km : k∈K := by
      apply mem_pi.mpr
      intro p hp
      have dvd : p^n.factorization p∣n :=
        ((prime p hp).pow_dvd_iff_le_factorization np.ne').mpr le_rfl
      have cap := Nat.le_of_dvd np dvd
      have lt : n.factorization p < p^n.factorization p :=
        Nat.lt_pow_self (prime p hp).one_lt
      exact mem_range.mpr (by dsimp [k]; omega)
    exact mem_image.mpr ⟨k,km,by
      dsimp [F,k]
      exact (prod_attach S (fun p => p^n.factorization p)).trans (product n hn)⟩
  have prodF (k : ∀ p∈S, ℕ) :
      ((F k:ℕ):ℝ)^(-σ)=∏ p∈S.attach, w p.val ^ k p.val p.property := by
    dsimp [F]
    have h (R : Finset {p // p∈S}) :
        ((∏ p∈R, p.val^k p.val p.property:ℕ):ℝ)^(-σ) =
          ∏ p∈R, w p.val ^ k p.val p.property := by
      induction R using Finset.induction_on with
      | empty => simp
      | insert p R hp ih =>
        rw [prod_insert hp,prod_insert hp,Nat.cast_mul,
          Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),ih]
        congr 1
        rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg _)]
        change (p.val:ℝ)^((k p.val p.property:ℝ)*(-σ)) = ((p.val:ℝ)^(-σ))^k p.val p.property
        rw [mul_comm (k p.val p.property:ℝ) (-σ),Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_natCast]
    exact h S.attach
  have sumW : (∑ n∈D, (n:ℝ)^(-σ)) ≤
      ∏ p∈S, ∑ j∈range (M+1), w p^j := by
    calc
      _ ≤ ∑ n∈K.image F, (n:ℝ)^(-σ) :=
        sum_le_sum_of_subset_of_nonneg sub (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ∑ k∈K, ((F k:ℕ):ℝ)^(-σ) :=
        sum_image_le_of_nonneg (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = _ := by
        rw [sum_congr rfl (fun k _ => prodF k),Finset.prod_sum]
  have geo (x : ℝ) (xp : 0≤x) (xl : x<1) (n : ℕ) :
      (∑ j∈range n, x^j) ≤ (1-x)⁻¹ := by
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
  have euler : (∏ p∈S, ∑ j∈range (M+1), w p^j) ≤
      ∏ p∈S, (1-w p)⁻¹ := by
    apply prod_le_prod
    · intro p hp
      exact sum_nonneg fun j _ => pow_nonneg (wp p hp).le _
    · intro p hp
      exact geo (w p) (wp p hp).le (wlt p hp) _
  have point (n : ℕ) (hn : n∈D) : (1:ℝ)≤(M:ℝ)^σ*(n:ℝ)^(-σ) := by
    have h := mem_Icc.mp (mem_filter.mp hn).1
    have np : (0:ℝ)<n := by exact_mod_cast h.1
    have r := Real.rpow_le_rpow np.le (show (n:ℝ)≤M by exact_mod_cast h.2) sp.le
    rw [Real.rpow_neg np.le,← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos np _)).mpr (by simpa using r)
  calc
    ((D.card:ℕ):ℝ) = ∑ _n∈D, (1:ℝ) := by simp
    _ ≤ ∑ n∈D, (M:ℝ)^σ*(n:ℝ)^(-σ) := sum_le_sum point
    _ = (M:ℝ)^σ*(∑ n∈D, (n:ℝ)^(-σ)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sumW.trans euler) (Real.rpow_nonneg (Nat.cast_nonneg _) _)


set_option maxHeartbeats 3000000 in
/-- The truncated profile comparison of Theorem 5. The profile encoding
g is the actual S-part; the identity for small profiles is supplied by
finite Mobius inversion. Boundary witnesses are charged only once,
independently of the magnitude of the shift. -/
theorem profile_truncated_comparison (S : Finset ℕ) (M s : ℕ)
    (mp : 0<M) (g : ℕ→ℕ) (f coeff : ℕ→ℝ)
    (gp : ∀ b, 0<b → 0<g b)
    (gd : ∀ b, g b∣b)
    (gs : ∀ b, (g b).primeFactors⊆S)
    (equiv : ∀ b d, 0<b → d∈profileSmoothPrefix S M → (d∣g b ↔ d∣b))
    (f0 : ∀ n, 0≤f n) (f1 : ∀ n, f n≤1)
    (exactSmall : ∀ v, 0<v → v≤M → v.primeFactors⊆S →
      f v = ∑ d∈profileSmoothPrefix S M, if d∣v then coeff d else 0) :
    |(∑ b∈window 0 M,f (g b))-(∑ b∈window s M,f (g b))| ≤
      (∑ d∈profileSmoothPrefix S M, |coeff d|) +
      ∑ m∈profileSmoothBoundary S M,
        (1+∑ d∈profileSmoothPrefix S M, if d∣m then |coeff d| else 0) := by
  classical
  let D := profileSmoothPrefix S M
  let B := profileSmoothBoundary S M
  let L := fun b => ∑ d∈D, if d∣g b then coeff d else 0
  let C := fun m => (1:ℝ)+∑ d∈D, if d∣m then |coeff d| else 0
  have C0 (m : ℕ) : 0≤C m := by
    dsimp [C]
    have z : 0≤∑ d∈D, if d∣m then |coeff d| else 0 :=
      sum_nonneg fun d _ => by split <;> positivity
    linarith only [z]
  have source (b : ℕ) (hb : b∈window 0 M) : f (g b)=L b := by
    have bp := (mem_Ioc.mp hb).1
    have bm := (mem_Ioc.mp hb).2
    exact exactSmall (g b) (gp b bp) ((Nat.le_of_dvd bp (gd b)).trans (by simpa using bm)) (gs b)
  have err (b : ℕ) (bp : 0<b) :
      |L b-f (g b)|≤∑ m∈B, if m∣b then C m else 0 := by
    by_cases small : g b≤M
    · rw [show f (g b)=L b from exactSmall _ (gp b bp) small (gs b),sub_self,abs_zero]
      exact sum_nonneg fun m _ => by split <;> first | exact C0 m | exact le_rfl
    have large : M<g b := lt_of_not_ge small
    obtain ⟨m,hm,_,mv⟩ := profile_boundary_extension S M (g b) 1
      (gp b bp) (gs b) (one_dvd _) (by omega) large
    have one : (1:ℝ)≤∑ m∈B, if m∣b then 1 else 0 := by
      have h := single_le_sum
        (f:=fun m : ℕ => if m∣b then (1:ℝ) else 0)
        (fun m _ => by change (0:ℝ) ≤ (if m∣b then 1 else 0); split <;> norm_num) hm
      simpa only [if_pos (mv.trans (gd b))] using h
    let W := fun m d : ℕ => if m∣b ∧ d∣m then |coeff d| else 0
    have point (d : ℕ) (hd : d∈D) :
        (if d∣g b then |coeff d| else 0)≤∑ m∈B,W m d := by
      by_cases dv : d∣g b
      · obtain ⟨m,hm,dm,mv⟩ := profile_boundary_extension S M (g b) d
          (gp b bp) (gs b) dv (mem_Icc.mp (mem_filter.mp hd).1).2 large
        rw [if_pos dv]
        have h := single_le_sum (f:=fun m=>W m d)
          (fun m _ => by dsimp [W]; split <;> positivity) hm
        have md : m∣b ∧ d∣m := ⟨mv.trans (gd b),dm⟩
        simpa only [W,if_pos md] using h
      · rw [if_neg dv]
        exact sum_nonneg fun m _ => by dsimp [W]; split <;> positivity
    have h := sum_le_sum point
    rw [sum_comm] at h
    have weighted :
        (∑ d∈D, if d∣g b then |coeff d| else 0) ≤
        ∑ m∈B, if m∣b then (∑ d∈D, if d∣m then |coeff d| else 0) else 0 := by
      refine h.trans_eq (sum_congr rfl ?_)
      intro m _
      by_cases dv : m∣b <;> simp [W,dv]
    have triangle : |L b|≤∑ d∈D, if d∣g b then |coeff d| else 0 := by
      dsimp [L]
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl ?_)
      intro d _
      by_cases dv : d∣g b <;> simp [dv]
    have comb :
        (∑ m∈B, if m∣b then C m else 0) =
          (∑ m∈B, if m∣b then (1:ℝ) else 0) +
          ∑ m∈B, if m∣b then (∑ d∈D, if d∣m then |coeff d| else 0) else 0 := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro m _
      by_cases dv : m∣b <;> simp [C,dv]
    rw [comb]
    have z := abs_sub_le (L b) 0 (f (g b))
    rw [sub_zero,zero_sub,abs_neg,abs_of_nonneg (f0 _)] at z
    linarith only [triangle,weighted,one,z,f1 (g b)]
  have expand (J : Finset ℕ) (pos : ∀ b∈J, 0<b) :
      (∑ b∈J,L b)=∑ d∈D, coeff d*(countLevel J d:ℝ) := by
    dsimp only [L]
    rw [sum_comm]
    apply sum_congr rfl
    intro d hd
    have eq : (∑ b∈J, if d∣g b then coeff d else 0) =
        ∑ b∈J, if d∣b then coeff d else 0 := by
      apply sum_congr rfl
      intro b hb
      by_cases dv : d∣b
      · simp [dv,(equiv b d (pos b hb) hd).mpr dv]
      · have nd : ¬d∣g b := fun h=>dv ((equiv b d (pos b hb) hd).mp h)
        simp [dv,nd]
    rw [eq,← sum_filter]
    simp [countLevel,mul_comm]
  have drift : |(∑ b∈window 0 M,L b)-(∑ b∈window s M,L b)| ≤
      ∑ d∈D, |coeff d| := by
    rw [expand (window 0 M) (fun b hb=>(mem_Ioc.mp hb).1),
      expand (window s M) (fun b hb=>Nat.zero_lt_of_lt (mem_Ioc.mp hb).1),← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro d hd
    have dp : 0<d := (mem_Icc.mp (mem_filter.mp hd).1).1
    have c0 : countLevel (window 0 M) d=M/d := by
      rw [countLevel_window 0 M d dp]
      simp
    obtain ⟨lo,hi⟩ := countLevel_window_error s M d dp
    have loR : ((M/d:ℕ):ℝ)≤countLevel (window s M) d := by exact_mod_cast lo
    have hiR : (countLevel (window s M) d:ℝ)≤((M/d:ℕ):ℝ)+1 := by exact_mod_cast hi
    rw [← mul_sub,abs_mul,c0]
    have bd : |((M/d:ℕ):ℝ)-(countLevel (window s M) d:ℝ)|≤1 := by
      rw [abs_le]
      constructor <;> linarith only [loR,hiR]
    simpa using mul_le_mul_of_nonneg_left bd (abs_nonneg (coeff d))
  have errorSum : |(∑ b∈window s M,L b)-(∑ b∈window s M,f (g b))| ≤
      ∑ m∈B,C m := by
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ b∈window s M, |L b-f (g b)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ b∈window s M,∑ m∈B,if m∣b then C m else 0 :=
        sum_le_sum fun b hb => err b (Nat.zero_lt_of_lt (mem_Ioc.mp hb).1)
      _ = ∑ m∈B,C m*(countLevel (window s M) m:ℝ) := by
        rw [sum_comm]
        apply sum_congr rfl
        intro m _
        rw [← sum_filter]
        simp [countLevel,mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro m hm
        have big : M<m := (mem_filter.mp hm).2
        have cap := (countLevel_window_error s M m (by omega)).2
        rw [Nat.div_eq_of_lt big,zero_add] at cap
        have h : (countLevel (window s M) m:ℝ)≤1 := by exact_mod_cast cap
        simpa using mul_le_mul_of_nonneg_left h (C0 m)
  rw [sum_congr rfl source]
  have z := abs_sub_le (∑ b∈window 0 M,L b) (∑ b∈window s M,L b)
    (∑ b∈window s M,f (g b))
  exact z.trans (add_le_add drift errorSum)


/-- Encode a profile by its actual S-part, without the auxiliary
small-prime relabeling. -/
def profilePart (S : Finset ℕ) (b : ℕ) : ℕ :=
  ∏ p∈S, p^b.factorization p

private theorem profilePart_pos (S : Finset ℕ) (prime : ∀ p∈S,p.Prime) (b : ℕ) :
    0<profilePart S b := by
  unfold profilePart
  exact prod_pos fun p hp=>pow_pos (prime p hp).pos _

private theorem profilePart_factorization (S : Finset ℕ) (prime : ∀ p∈S,p.Prime) (b p : ℕ) :
    (profilePart S b).factorization p = intervalProfile S b p := by
  classical
  unfold profilePart
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (prime q hq).ne_zero)]
  simp only [Finsupp.finset_sum_apply]
  have eq : (∑ q∈S,(q^b.factorization q).factorization p) =
      ∑ q∈S, if q=p then b.factorization q else 0 := by
    apply sum_congr rfl
    intro q hq
    rw [(prime q hq).factorization_pow,Finsupp.single_apply]
  rw [eq]
  by_cases ps : p∈S
  · rw [intervalProfile,if_pos ps]
    rw [sum_eq_single p]
    · simp
    · intro q _ ne
      simp [ne]
    · exact fun h => (h ps).elim
  · rw [intervalProfile,if_neg ps]
    apply sum_eq_zero
    intro q hq
    have ne : q≠p := fun e=>ps (e ▸ hq)
    simp [ne]

private theorem profilePart_dvd (S : Finset ℕ) (prime : ∀ p∈S,p.Prime) (b : ℕ) :
    profilePart S b∣b := by
  by_cases bp : b=0
  · simp [bp]
  apply (Nat.factorization_prime_le_iff_dvd (profilePart_pos S prime b).ne' bp).mp
  intro p _
  rw [profilePart_factorization S prime b p]
  unfold intervalProfile
  split <;> omega

private theorem profilePart_smooth (S : Finset ℕ) (prime : ∀ p∈S,p.Prime) (b : ℕ) :
    (profilePart S b).primeFactors⊆S := by
  intro p hp
  by_contra h
  have z := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
    (profilePart_pos S prime b).ne' (Nat.mem_primeFactors.mp hp).2.1
  rw [profilePart_factorization S prime b p,intervalProfile,if_neg h] at z
  omega

private theorem profilePart_dvd_iff (S : Finset ℕ) (prime : ∀ p∈S,p.Prime)
    {b d : ℕ} (bp : 0<b) (dp : 0<d) (smooth : d.primeFactors⊆S) :
    d∣profilePart S b ↔ d∣b := by
  constructor
  · exact fun h=>h.trans (profilePart_dvd S prime b)
  · intro h
    apply (Nat.factorization_prime_le_iff_dvd dp.ne' (profilePart_pos S prime b).ne').mp
    intro p pp
    rw [profilePart_factorization S prime b p,intervalProfile]
    by_cases ps : p∈S
    · rw [if_pos ps]
      exact (Nat.factorization_prime_le_iff_dvd dp.ne' bp.ne').mpr h p pp
    · rw [if_neg ps]
      have eq : d.factorization p=0 := by
        by_contra nz
        exact ps (smooth (by simpa [Nat.support_factorization] using
          (Finsupp.mem_support_iff.mpr nz : p∈d.factorization.support)))
      simp [eq]

open scoped ArithmeticFunction

/-- Exact finite inversion on the smooth downset, with coefficient
absolute value bounded by the number of divisors. This uses the
Dirichlet convolution identity in Mathlib, not an analytic estimate. -/
theorem profile_mobius_coefficients (S : Finset ℕ) (M : ℕ)
    (f : ℕ→ℝ) (f0 : ∀ n, 0≤f n) (f1 : ∀ n, f n≤1) :
    ∃ coeff : ℕ→ℝ,
      (∀ d, |coeff d|≤d.divisors.card) ∧
      (∀ v, 0<v → v≤M → v.primeFactors⊆S →
        f v=∑ d∈profileSmoothPrefix S M, if d∣v then coeff d else 0) := by
  classical
  let F : ArithmeticFunction ℝ := ⟨fun n=>if n=0 then 0 else f n,by simp⟩
  let G : ArithmeticFunction ℝ := F*(ArithmeticFunction.moebius : ArithmeticFunction ℝ)
  refine ⟨G,?_,?_⟩
  · intro d
    change |G d|≤_
    unfold G
    rw [ArithmeticFunction.mul_apply]
    have term (x : ℕ×ℕ) (hx : x∈d.divisorsAntidiagonal) :
        |F x.1*(ArithmeticFunction.moebius : ArithmeticFunction ℝ) x.2|≤1 := by
      have xp := Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx
      have Fp : F x.1=f x.1 := by simp [F,xp,ArithmeticFunction.coe_mk]
      rw [Fp,abs_mul,abs_of_nonneg (f0 _)]
      have mub : |(ArithmeticFunction.moebius x.2:ℝ)|≤1 := by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=x.2))
      exact (mul_le_mul_of_nonneg_right (f1 _) (abs_nonneg _)).trans (by simpa using mub)
    have card : d.divisorsAntidiagonal.card≤d.divisors.card := by
      apply card_le_card_of_injOn Prod.fst
      · intro x hx
        obtain ⟨he,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        exact Nat.mem_divisors.mpr ⟨⟨x.2,he.symm⟩,hn⟩
      · intro x hx y hy e
        obtain ⟨xe,_⟩ := Nat.mem_divisorsAntidiagonal.mp hx
        obtain ⟨ye,_⟩ := Nat.mem_divisorsAntidiagonal.mp hy
        have xp := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx)
        have eq : x.1*x.2=x.1*y.2 := by rw [xe,e,ye]
        exact Prod.ext e (Nat.eq_of_mul_eq_mul_left xp eq)
    calc
      _ ≤ ∑ x∈d.divisorsAntidiagonal,|F x.1*(ArithmeticFunction.moebius : ArithmeticFunction ℝ) x.2| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x∈d.divisorsAntidiagonal,(1:ℝ) := sum_le_sum term
      _ ≤ _ := by simp only [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast card
  · intro v vp vm vs
    have convolution : G*(ArithmeticFunction.zeta : ArithmeticFunction ℝ)=F := by
      dsimp [G]
      rw [mul_assoc,ArithmeticFunction.coe_moebius_mul_coe_zeta,mul_one]
    have h := congrArg (fun H : ArithmeticFunction ℝ=>H v) convolution
    change (G*(ArithmeticFunction.zeta : ArithmeticFunction ℝ)) v=F v at h
    rw [ArithmeticFunction.coe_mul_zeta_apply] at h
    have fv : F v=f v := by simp [F,vp.ne',ArithmeticFunction.coe_mk]
    rw [fv] at h
    rw [← sum_filter,← h]
    congr 1
    ext d
    constructor
    · intro hd
      have dvd := Nat.dvd_of_mem_divisors hd
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos dvd vp,(Nat.le_of_dvd vp dvd).trans vm⟩,?_⟩,dvd⟩
      intro p hp
      obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hp
      exact vs (Nat.mem_primeFactors.mpr ⟨pp,pd.trans dvd,vp.ne'⟩)
    · intro hd
      exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,vp.ne'⟩

/-- Uniform finite discrepancy for any bounded observable of the actual
prime-exponent profiles. The right side depends on smooth divisors and
the crossing moduli, not on the location of the target interval. -/
theorem profile_observable_discrepancy (S : Finset ℕ) (M s : ℕ) (mp : 0<M)
    (prime : ∀ p∈S,p.Prime) (f : ℕ→ℝ) (f0 : ∀ n, 0≤f n) (f1 : ∀ n, f n≤1) :
    |(∑ b∈window 0 M,f (profilePart S b))-(∑ b∈window s M,f (profilePart S b))| ≤
      (∑ d∈profileSmoothPrefix S M,(d.divisors.card:ℝ))+
      ∑ m∈profileSmoothBoundary S M,
        (1+∑ d∈profileSmoothPrefix S M,if d∣m then (d.divisors.card:ℝ) else 0) := by
  obtain ⟨coeff,bound,inv⟩ := profile_mobius_coefficients S M f f0 f1
  have h := profile_truncated_comparison S M s mp (profilePart S) f coeff
    (fun b _=>profilePart_pos S prime b) (profilePart_dvd S prime)
    (profilePart_smooth S prime)
    (fun b d bp hd=>profilePart_dvd_iff S prime bp
      (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_filter.mp hd).2) f0 f1 inv
  refine h.trans (add_le_add (sum_le_sum fun d _=>bound d) ?_)
  apply sum_le_sum
  intro m _
  apply add_le_add_left
  apply sum_le_sum
  intro d _
  split <;> first | exact bound d | exact le_rfl


/-- The actual histogram loss is the discrepancy of the indicator of
the profiles with a positive source surplus. -/
theorem interval_profile_histogram_bound (S : Finset ℕ) (M s : ℕ) (mp : 0<M)
    (prime : ∀ p∈S,p.Prime) :
    (intervalProfileLoss S M s:ℝ) ≤
      (∑ d∈profileSmoothPrefix S M,(d.divisors.card:ℝ))+
      ∑ m∈profileSmoothBoundary S M,
        (1+∑ d∈profileSmoothPrefix S M,if d∣m then (d.divisors.card:ℝ) else 0) := by
  classical
  let g := intervalProfile S
  let W := window 0 M
  let I := window s M
  let V := W.image g
  let X := fun v => (W.filter (fun b=>g b=v)).card
  let Y := fun v => (I.filter (fun b=>g b=v)).card
  let U := V.filter (fun v=>Y v<X v)
  let f := fun n : ℕ => if g n∈U then (1:ℝ) else 0
  have pe (b : ℕ) : g (profilePart S b)=g b := by
    funext p
    change intervalProfile S (profilePart S b) p=intervalProfile S b p
    by_cases ps : p∈S
    · unfold intervalProfile
      rw [if_pos ps,profilePart_factorization S prime b p]
      simp [intervalProfile,ps]
    · simp [intervalProfile,ps]
  have count (J : Finset ℕ) :
      (∑ b∈J,f (profilePart S b)) =
        ∑ v∈U,((J.filter (fun b=>g b=v)).card:ℝ) := by
    let Q := J.filter (fun b=>g b∈U)
    have maps : Q.toSet.MapsTo g U := fun b hb=>(mem_filter.mp hb).2
    have h := card_eq_sum_card_fiberwise maps
    have eq : Q.card=∑ v∈U,(J.filter (fun b=>g b=v)).card := by
      rw [h]
      apply sum_congr rfl
      intro v hv
      congr 1
      ext b
      simp only [Q,mem_filter]
      constructor
      · rintro ⟨⟨bj,_⟩,bv⟩
        exact ⟨bj,bv⟩
      · rintro ⟨bj,bv⟩
        exact ⟨⟨bj,bv.symm ▸ hv⟩,bv⟩
    calc
      _ = ∑ b∈J, if g b∈U then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro b _
        simp [f,pe b]
      _ = (Q.card:ℝ) := by rw [← sum_filter]; simp [Q]
      _ = _ := by exact_mod_cast eq
  have loss : (intervalProfileLoss S M s:ℝ) =
      ∑ v∈U,((X v:ℝ)-(Y v:ℝ)) := by
    unfold intervalProfileLoss
    rw [Nat.cast_sum]
    change (∑ v∈V,((X v-Y v:ℕ):ℝ))=_
    dsimp only [U]
    rw [sum_filter]
    apply sum_congr rfl
    intro v _
    by_cases h : Y v<X v
    · rw [if_pos h,Nat.cast_sub h.le]
    · rw [if_neg h,Nat.sub_eq_zero_of_le (le_of_not_gt h),Nat.cast_zero]
  have h := profile_observable_discrepancy S M s mp prime f
    (fun n=>by dsimp [f]; split <;> norm_num)
    (fun n=>by dsimp [f]; split <;> norm_num)
  rw [count W,count I,← sum_sub_distrib] at h
  change |∑ v∈U,((X v:ℝ)-(Y v:ℝ))|≤_ at h
  rw [← loss,abs_of_nonneg (Nat.cast_nonneg _)] at h
  exact h

private theorem prime_mul_divisor_card (k p : ℕ) (kp : 0<k) (pp : p.Prime) :
    (k*p).divisors.card≤2*k.divisors.card := by
  classical
  have sub : (k*p).divisors⊆k.divisors ∪ (k.divisors.image (fun d=>d*p)) := by
    intro d hd
    have dv := Nat.dvd_of_mem_divisors hd
    by_cases pd : p∣d
    · obtain ⟨e,he⟩ := pd
      have dd : e∣k := by
        obtain ⟨u,hu⟩ := dv
        refine ⟨u,?_⟩
        apply Nat.eq_of_mul_eq_mul_left pp.pos
        calc
          p*k = k*p := Nat.mul_comm _ _
          _ = d*u := hu
          _ = p*(e*u) := by rw [he,Nat.mul_assoc]
      exact mem_union.mpr (Or.inr (mem_image.mpr
        ⟨e,Nat.mem_divisors.mpr ⟨dd,kp.ne'⟩,by rw [he,Nat.mul_comm]⟩))
    · have cop : p.Coprime d := (pp.coprime_iff_not_dvd).mpr pd
      have dd : d∣k := cop.symm.dvd_of_dvd_mul_right dv
      exact mem_union.mpr (Or.inl (Nat.mem_divisors.mpr ⟨dd,kp.ne'⟩))
  calc
    _ ≤ (k.divisors ∪ (k.divisors.image (fun d=>d*p))).card := card_le_card sub
    _ ≤ k.divisors.card+(k.divisors.image (fun d=>d*p)).card := card_union_le _ _
    _ ≤ _ := by have h := card_image_le (s:=k.divisors) (f:=fun d=>d*p); omega

/-- Polynomial loss bound in terms of the smooth-prefix count and a
uniform divisor bound on its members. The extra prime in a crossing
modulus can be arbitrarily large. -/
theorem interval_profile_loss_smooth_bound (S : Finset ℕ) (M s : ℕ)
    (mp : 0<M) (prime : ∀ p∈S,p.Prime) (B : ℝ) (B0 : 0≤B)
    (db : ∀ d∈profileSmoothPrefix S M,(d.divisors.card:ℝ)≤B) :
    (intervalProfileLoss S M s:ℝ) ≤
      ((profileSmoothPrefix S M).card:ℝ)*(B+(S.card:ℝ)*(1+2*B^2)) := by
  classical
  let D := profileSmoothPrefix S M
  let E := profileSmoothBoundary S M
  have dsum : (∑ d∈D,(d.divisors.card:ℝ))≤(D.card:ℝ)*B := by
    calc
      _ ≤ ∑ _d∈D,B := sum_le_sum db
      _ = _ := by simp
  have msum (m : ℕ) (hm : m∈E) :
      (∑ d∈D,if d∣m then (d.divisors.card:ℝ) else 0)≤2*B^2 := by
    obtain ⟨mm,big⟩ := mem_filter.mp hm
    obtain ⟨z,hz,eq⟩ := mem_image.mp mm
    obtain ⟨hk,hp⟩ := mem_product.mp hz
    have kp : 0<z.1 := (mem_Icc.mp (mem_filter.mp hk).1).1
    have pp := prime z.2 hp
    have pos : 0<m := by omega
    let F := D.filter (·∣m)
    have sub : F⊆m.divisors := fun d hd=>
      Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2,pos.ne'⟩
    have cap : (F.card:ℝ)≤2*B := by
      have h := (card_le_card sub).trans (show m.divisors.card≤2*z.1.divisors.card by
        rw [← eq]
        exact prime_mul_divisor_card z.1 z.2 kp pp)
      have hR : (F.card:ℝ)≤2*(z.1.divisors.card:ℝ) := by exact_mod_cast h
      linarith only [hR,db z.1 hk]
    rw [← sum_filter]
    change (∑ d∈F,(d.divisors.card:ℝ))≤_
    calc
      _ ≤ ∑ _d∈F,B := sum_le_sum fun d hd=>db d (mem_filter.mp hd).1
      _ = (F.card:ℝ)*B := by simp
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right cap B0
        nlinarith only [h]
  have esum : (∑ m∈E,(1+∑ d∈D,if d∣m then (d.divisors.card:ℝ) else 0))≤
      (D.card:ℝ)*(S.card:ℝ)*(1+2*B^2) := by
    calc
      _ ≤ ∑ _m∈E,(1+2*B^2) := sum_le_sum fun m hm=>add_le_add_left (msum m hm) 1
      _ = (E.card:ℝ)*(1+2*B^2) := by simp <;> ring
      _ ≤ _ := by
        have cap : (E.card:ℝ)≤(D.card:ℝ)*(S.card:ℝ) := by
          exact_mod_cast profile_boundary_card S M
        exact mul_le_mul_of_nonneg_right cap (by positivity)
  have h := interval_profile_histogram_bound S M s mp prime
  change (intervalProfileLoss S M s:ℝ)≤(D.card:ℝ)*(B+(S.card:ℝ)*(1+2*B^2))
  exact (h.trans (add_le_add dsum esum)).trans_eq (by ring)

end
end Erdos708
