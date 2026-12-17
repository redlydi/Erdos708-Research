import Erdos708.CappedActualPredecessor
import Erdos708.AnalyticFiniteInputs
import Erdos708.DenseRounding
import Erdos708.Overlap
import Mathlib.NumberTheory.Harmonic.Bounds

namespace Erdos708
open Finset
noncomputable section

/-- §4 (8): a short forbidden-power quotient may be sifted at any
smaller cutoff W not exceeding its length, without claiming a relative
sieve estimate at that length. -/
theorem capped_actual_forbidden_short_power (s M k U W p j : ℕ)
    (kp : 0 < k) (pp : p.Prime) (up : U < p) (cop : k.Coprime (p^j))
    (hw : 2 ≤ W) (wu : W ≤ U) (len : (W:ℝ) ≤ (M:ℝ)/↑(k*p^j)) :
    (((cappedActualExactBank s M k U).filter (fun b => p^j ∣ b)).card:ℝ) ≤
      72*((M:ℝ)/↑(k*p^j))/Real.log W := by
  let q := p^j
  have qp : 0 < q := pow_pos pp.pos _
  have Kp : 0 < k*q := Nat.mul_pos kp qp
  have Kreal : (0:ℝ) < ↑(k*q) := by exact_mod_cast Kp
  have free : ∀ r ∈ primesTo U, ¬r ∣ q := by
    intro r hr h
    obtain ⟨hl,pr⟩ := mem_filter.mp hr
    have le : r ≤ U := Nat.le_of_lt_succ (mem_range.mp hl)
    have dv : r ∣ p := pr.dvd_of_dvd_pow h
    have eq := (Nat.prime_dvd_prime_iff_eq pr pp).mp dv
    omega
  have subWU : primesTo W ⊆ primesTo U := by
    intro r hr
    obtain ⟨hl,pr⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hl).trans_le (Nat.add_le_add_right wu 1)),pr⟩
  let X := (window s M).filter (fun b => k*q ∣ b ∧ ∀ r ∈ primesTo W, ¬r ∣ b/k)
  have sub : (cappedActualExactBank s M k U).filter (fun b => q ∣ b) ⊆ X := by
    intro b hb
    obtain ⟨hbank,qb⟩ := mem_filter.mp hb
    obtain ⟨bw,kb,_,clean⟩ := mem_filter.mp hbank
    exact mem_filter.mpr ⟨bw,cop.mul_dvd_of_dvd_of_dvd kb qb,fun r h => clean r (subWU h)⟩
  have fl (x : ℕ) : ⌊(x:ℝ)/↑(k*q)⌋₊ = x/(k*q) := by
    apply le_antisymm
    · apply (Nat.le_div_iff_mul_le Kp).mpr
      have b := (le_div_iff₀ Kreal).mp (Nat.floor_le
        (show 0 ≤ (x:ℝ)/↑(k*q) by positivity))
      exact_mod_cast b
    · apply Nat.le_floor
      apply (le_div_iff₀ Kreal).mpr
      exact_mod_cast Nat.div_mul_le_self x (k*q)
  have hw' : (2:ℝ) ≤ W := by exact_mod_cast hw
  have count := selberg_real_short_window ((s:ℝ)/↑(k*q)) ((M:ℝ)/↑(k*q))
    W (by positivity) hw' len (primesTo W) (fun r rp rl =>
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp rl)),rp⟩)
  rw [← add_div,← Nat.cast_add,fl,fl] at count
  have card : (X.card:ℝ) ≤ 72*((M:ℝ)/↑(k*q))/Real.log W := by
    unfold X
    rw [anchor_exact_profile_quotient s M k q (primesTo W) kp qp
      (fun r hr => (mem_filter.mp hr).2) (fun r hr => free r (subWU hr))]
    exact count
  exact (Nat.cast_le.mpr (card_le_card sub)).trans card

/-- Explicit prime-power label count used for the short dyadic quotient bands. -/
theorem capped_prime_power_band_count (Q : Finset (ℕ × ℕ)) (N : ℕ) (n1 : 1 < N)
    (hQ : ∀ u ∈ Q, u.1.Prime ∧ 0 < u.2 ∧ u.1^u.2 ≤ N) :
    (Q.card:ℝ) ≤ (6+2*Real.log 4)*(N:ℝ)/Real.log N+(N.sqrt:ℝ)*Nat.log 2 N := by
  let f (u : ℕ × ℕ) : Sigma (fun _ : ℕ => ℕ) := ⟨u.1,u.2⟩
  have inj : Function.Injective f := by
    intro x y he
    have h₁ := congrArg Sigma.fst he
    have h₂ := congrArg (fun z : Sigma (fun _ : ℕ => ℕ) => z.2) he
    exact Prod.ext h₁ h₂
  have sub : Q.image f ⊆ (primesTo N).sigma (exponentsTo N) := by
    intro y hy
    obtain ⟨u,uh,rfl⟩ := mem_image.mp hy
    obtain ⟨pp,jp,pow⟩ := hQ u uh
    have hp : u.1 ≤ N := (Nat.le_self_pow (by omega : u.2 ≠ 0) _).trans pow
    have hj : u.2 ≤ N := (Nat.lt_pow_self pp.one_lt).le.trans pow
    simp only [f,mem_sigma,primesTo,exponentsTo,mem_filter,mem_range,mem_Icc]
    exact ⟨⟨by omega,pp⟩,⟨⟨by omega,hj⟩,pow⟩⟩
  have hc := (card_le_card sub).trans (prime_power_level_count_le N (by omega))
  rw [card_image_of_injective _ inj] at hc
  have hn : (1:ℝ) < N := by exact_mod_cast n1
  have logp := Real.log_pos hn
  have prime := (le_div_iff₀ logp).mpr (prime_count_log_bound N n1)
  push_cast at prime
  have hh : (Q.card:ℝ) ≤ (primesTo N).card + (N.sqrt:ℝ)*Nat.log 2 N := by exact_mod_cast hc
  linarith only [hh,prime]

/-- §4 (8): the cost of one short dyadic quotient bucket, including
higher powers and exact integer floors, before summing the buckets. -/
theorem capped_actual_forbidden_dyadic_bucket (s M k U i : ℕ) (Q : Finset (ℕ×ℕ))
    (kp : 0<k) (hu : 2≤U) (ipos : 1 ≤ i)
    (qdata : ∀ u ∈ Q, u.1.Prime ∧ U<u.1 ∧ 0<u.2 ∧ k.Coprime (u.1^u.2) ∧
      (2:ℝ)^i ≤ (M:ℝ)/↑(k*(u.1^u.2)) ∧ (M:ℝ)/↑(k*(u.1^u.2)) ≤ (2:ℝ)^(i+1)) :
    let N := ⌊((M:ℝ)/k)/(2:ℝ)^i⌋₊
    let W := min U (2^i)
    1<N →
    ((Q.biUnion (fun u => (cappedActualExactBank s M k U).filter
        (fun b => u.1^u.2 ∣ b))).card:ℝ) ≤
      ((6+2*Real.log 4)*(N:ℝ)/Real.log N+(N.sqrt:ℝ)*Nat.log 2 N)*
        (72*(2:ℝ)^(i+1)/Real.log W) := by
  intro N W n1
  let F := fun u : ℕ×ℕ => (cappedActualExactBank s M k U).filter (fun b => u.1^u.2 ∣ b)
  have w2 : 2≤W := le_min hu (by
    simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℕ)≤2) ipos :
      (2:ℕ)^1≤2^i))
  have wp : 0<Real.log (W:ℝ) := Real.log_pos (by exact_mod_cast (show 1<W by omega))
  have qN (u : ℕ×ℕ) (uh : u ∈ Q) : u.1^u.2 ≤ N := by
    obtain ⟨pp,_,_,_,lo,_⟩ := qdata u uh
    have qpos : (0:ℝ)<(u.1:ℝ)^u.2 := pow_pos (Nat.cast_pos.mpr pp.pos) _
    have kr : (0:ℝ)<k := Nat.cast_pos.mpr kp
    apply Nat.le_floor
    rw [Nat.cast_pow]
    apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^i)).mpr
    push_cast at lo
    have h := (le_div_iff₀ (mul_pos kr qpos)).mp lo
    apply (le_div_iff₀ kr).mpr
    convert h using 1 <;> ring
  have count := capped_prime_power_band_count Q N n1 (fun u uh =>
    ⟨(qdata u uh).1,(qdata u uh).2.2.1,qN u uh⟩)
  let bound := 72*(2:ℝ)^(i+1)/Real.log W
  have each (u : ℕ×ℕ) (uh : u ∈ Q) : ((F u).card:ℝ) ≤ bound := by
    obtain ⟨pp,up,_,cop,lo,hi⟩ := qdata u uh
    have Wh : (W:ℝ) ≤ (2:ℝ)^i := by
      exact_mod_cast (min_le_right U (2^i) : W ≤ 2^i)
    exact (capped_actual_forbidden_short_power s M k U W u.1 u.2 kp pp up cop w2 (min_le_left _ _)
      (Wh.trans lo)).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hi (by norm_num)) wp.le)
  calc
    _ ≤ ∑ u ∈ Q, ((F u).card:ℝ) := by exact_mod_cast (card_biUnion_le : (Q.biUnion F).card ≤ _)
    _ ≤ ∑ _u ∈ Q, bound := sum_le_sum each
    _ = (Q.card:ℝ)*bound := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right count (by unfold bound; positivity)

/-- §4 (8): the short quotients of length at least two are partitioned
by their integer dyadic scale; the cost is the sum of the checked bucket
bounds. A length below two is handled by the separate trivial quotient count. -/
theorem capped_actual_forbidden_dyadic_sum (s M k U : ℕ) (Q : Finset (ℕ×ℕ))
    (kp : 0<k) (hu : 2≤U)
    (qdata : ∀ u ∈ Q, u.1.Prime ∧ U<u.1 ∧ 0<u.2 ∧ k.Coprime (u.1^u.2) ∧
      (2:ℝ) ≤ (M:ℝ)/↑(k*(u.1^u.2))) :
    let i := fun u : ℕ×ℕ => Nat.log 2 ⌊(M:ℝ)/↑(k*(u.1^u.2))⌋₊
    let N := fun i : ℕ => ⌊((M:ℝ)/k)/(2:ℝ)^i⌋₊
    let W := fun i : ℕ => min U (2^i)
    ((Q.biUnion (fun u => (cappedActualExactBank s M k U).filter
        (fun b => u.1^u.2 ∣ b))).card:ℝ) ≤
      ∑ j ∈ Q.image i, ((6+2*Real.log 4)*(N j:ℝ)/Real.log (N j:ℝ)+
        ((N j).sqrt:ℝ)*Nat.log 2 (N j))*(72*(2:ℝ)^(j+1)/Real.log (W j:ℝ)) := by
  classical
  intro i N W
  let F := fun u : ℕ×ℕ => (cappedActualExactBank s M k U).filter (fun b => u.1^u.2 ∣ b)
  let B := fun j => Q.filter (fun u => i u = j)
  have scales (u : ℕ×ℕ) (huQ : u ∈ Q) :
      1 ≤ i u ∧ (2:ℝ)^(i u) ≤ (M:ℝ)/↑(k*(u.1^u.2)) ∧
        (M:ℝ)/↑(k*(u.1^u.2)) ≤ (2:ℝ)^(i u+1) := by
    let H : ℝ := (M:ℝ)/↑(k*(u.1^u.2))
    have h2 : (2:ℝ) ≤ H := (qdata u huQ).2.2.2.2
    have H2 : 2 ≤ ⌊H⌋₊ := Nat.le_floor h2
    have ip : 1 ≤ i u := Nat.log_pos (by decide : 1<2) H2
    have low : (2:ℕ)^(i u) ≤ ⌊H⌋₊ := Nat.pow_log_le_self 2 (x := ⌊H⌋₊) (by omega)
    have hi : ⌊H⌋₊ < (2:ℕ)^(i u+1) := Nat.lt_pow_succ_log_self (by decide) _
    have castLow : (2:ℝ)^(i u) ≤ (⌊H⌋₊:ℝ) := by exact_mod_cast low
    have castHi : (⌊H⌋₊:ℝ)+1 ≤ (2:ℝ)^(i u+1) := by
      exact_mod_cast (Nat.succ_le_of_lt hi)
    exact ⟨ip,castLow.trans (Nat.floor_le (by positivity)),
      (Nat.lt_floor_add_one H).le.trans castHi⟩
  have nBound (u : ℕ×ℕ) (huQ : u ∈ Q) : u.1^u.2 ≤ N (i u) := by
    have lo := (scales u huQ).2.1
    have qr : 0<(u.1:ℝ)^u.2 := pow_pos (Nat.cast_pos.mpr (qdata u huQ).1.pos) _
    have kr : (0:ℝ)<k := Nat.cast_pos.mpr kp
    apply Nat.le_floor
    rw [Nat.cast_pow]
    apply (le_div_iff₀ (by positivity : 0<(2:ℝ)^(i u))).mpr
    push_cast at lo
    have h := (le_div_iff₀ (mul_pos kr qr)).mp lo
    apply (le_div_iff₀ kr).mpr
    convert h using 1 <;> ring
  have eq : Q.biUnion F = (Q.image i).biUnion (fun j => (B j).biUnion F) := by
    ext b
    constructor
    · intro hb
      obtain ⟨u,uh,hF⟩ := mem_biUnion.mp hb
      exact mem_biUnion.mpr ⟨i u,mem_image.mpr ⟨u,uh,rfl⟩,
        mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨uh,rfl⟩,hF⟩⟩
    · intro hb
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hb
      obtain ⟨u,uh,hF⟩ := mem_biUnion.mp hj
      exact mem_biUnion.mpr ⟨u,(mem_filter.mp uh).1,hF⟩
  change ((Q.biUnion F).card:ℝ) ≤ _
  rw [eq]
  refine (show (((Q.image i).biUnion (fun j => (B j).biUnion F)).card:ℝ) ≤
    ∑ j ∈ Q.image i, (((B j).biUnion F).card:ℝ) by exact_mod_cast
      (card_biUnion_le : ((Q.image i).biUnion (fun j => (B j).biUnion F)).card ≤ _)).trans ?_
  apply sum_le_sum
  intro j hj
  obtain ⟨u,uh,rfl⟩ := mem_image.mp hj
  apply capped_actual_forbidden_dyadic_bucket s M k U (i u) (B (i u))
    kp hu (scales u uh).1
  · intro v hv
    obtain ⟨inQ,eq⟩ := mem_filter.mp hv
    obtain ⟨pr,ul,jp,cop,_⟩ := qdata v inQ
    have s := (scales v inQ).2
    change i v = i u at eq
    rw [eq] at s
    exact ⟨pr,ul,jp,cop,s⟩
  · have le : u.1 ≤ u.1^u.2 := Nat.le_self_pow (by have := (qdata u uh).2.2.1; omega) _
    exact (qdata u uh).1.one_lt.trans_le (le.trans (nBound u uh))

private theorem capped_prime_power_higher_level_error (N : ℕ) (n1 : 1<N) :
    (N.sqrt:ℝ)*Nat.log 2 N ≤ (16/Real.log 2)*(N:ℝ)/Real.log N := by
  let x : ℝ := N
  have x1 : (1:ℝ)<x := by dsimp only [x]; exact_mod_cast n1
  have xp : 0<x := zero_lt_one.trans x1
  have lx : 0<Real.log x := Real.log_pos x1
  have l2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have p := Nat.pow_log_le_self 2 (x := N) (by omega)
  have p' : (2:ℝ)^Nat.log 2 N ≤ x := by dsimp only [x]; exact_mod_cast p
  have logp := Real.log_le_log (by positivity : 0<(2:ℝ)^Nat.log 2 N) p'
  rw [Real.log_pow] at logp
  have nlog : (Nat.log 2 N:ℝ) ≤ Real.log x / Real.log 2 :=
    (le_div_iff₀ l2).mpr logp
  have root : (N.sqrt:ℝ) ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    dsimp only [x]
    exact_mod_cast Nat.sqrt_le' N
  let t := x^(1/4:ℝ)
  have tp : 0<t := Real.rpow_pos_of_pos xp _
  have small := Real.log_le_sub_one_of_pos tp
  change Real.log (x^(1/4:ℝ)) ≤ t-1 at small
  rw [Real.log_rpow xp] at small
  have ls : Real.log x ≤ 4*t := by linarith only [small]
  have sq : (Real.log x)^2 ≤ (4*t)^2 := pow_le_pow_left₀ lx.le ls _
  have eq : (4*t)^2 = 16*Real.sqrt x := by
    unfold t
    rw [mul_pow,← Real.rpow_mul_natCast xp.le,Real.sqrt_eq_rpow]
    norm_num
  rw [eq] at sq
  change (N.sqrt:ℝ)*Nat.log 2 N ≤ (16/Real.log 2)*x/Real.log x
  have err : (N.sqrt:ℝ)*Nat.log 2 N ≤ (16/Real.log 2)*x/Real.log x := by
    refine (mul_le_mul root nlog (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    apply (le_div_iff₀ lx).mpr
    have h := mul_le_mul_of_nonneg_left sq (show 0≤Real.sqrt x/Real.log 2 by positivity)
    have rootSq := Real.sq_sqrt xp.le
    calc
      _ = Real.sqrt x/Real.log 2*(Real.log x)^2 := by ring
      _ ≤ Real.sqrt x/Real.log 2*(16*Real.sqrt x) := h
      _ = _ := by
        calc
          _ = (16/Real.log 2)*(Real.sqrt x)^2 := by ring
          _ = _ := by rw [rootSq]
  exact err

/-- §4 (8): the higher-power contribution is uniformly of the same
Chebyshev order as the first-power contribution. -/
theorem capped_prime_power_band_count_log (Q : Finset (ℕ×ℕ)) (N : ℕ) (n1 : 1<N)
    (hQ : ∀ u ∈ Q, u.1.Prime ∧ 0 < u.2 ∧ u.1^u.2 ≤ N) :
    (Q.card:ℝ) ≤ (6+2*Real.log 4+16/Real.log 2)*(N:ℝ)/Real.log N := by
  let x : ℝ := N
  have x1 : (1:ℝ)<x := by dsimp only [x]; exact_mod_cast n1
  have xp : 0<x := zero_lt_one.trans x1
  have lx : 0<Real.log x := Real.log_pos x1
  have l2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have p := Nat.pow_log_le_self 2 (x := N) (by omega)
  have p' : (2:ℝ)^Nat.log 2 N ≤ x := by dsimp only [x]; exact_mod_cast p
  have logp := Real.log_le_log (by positivity : 0<(2:ℝ)^Nat.log 2 N) p'
  rw [Real.log_pow] at logp
  have nlog : (Nat.log 2 N:ℝ) ≤ Real.log x / Real.log 2 :=
    (le_div_iff₀ l2).mpr logp
  have root : (N.sqrt:ℝ) ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le
    dsimp only [x]
    exact_mod_cast Nat.sqrt_le' N
  let t := x^(1/4:ℝ)
  have tp : 0<t := Real.rpow_pos_of_pos xp _
  have small := Real.log_le_sub_one_of_pos tp
  change Real.log (x^(1/4:ℝ)) ≤ t-1 at small
  rw [Real.log_rpow xp] at small
  have ls : Real.log x ≤ 4*t := by linarith only [small]
  have sq : (Real.log x)^2 ≤ (4*t)^2 := pow_le_pow_left₀ lx.le ls _
  have eq : (4*t)^2 = 16*Real.sqrt x := by
    unfold t
    rw [mul_pow,← Real.rpow_mul_natCast xp.le,Real.sqrt_eq_rpow]
    norm_num
  rw [eq] at sq
  have err : (N.sqrt:ℝ)*Nat.log 2 N ≤ (16/Real.log 2)*x/Real.log x := by
    refine (mul_le_mul root nlog (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans ?_
    apply (le_div_iff₀ lx).mpr
    have h := mul_le_mul_of_nonneg_left sq (show 0≤Real.sqrt x/Real.log 2 by positivity)
    have rootSq := Real.sq_sqrt xp.le
    calc
      _ = Real.sqrt x/Real.log 2*(Real.log x)^2 := by ring
      _ ≤ Real.sqrt x/Real.log 2*(16*Real.sqrt x) := h
      _ = _ := by
        calc
          _ = (16/Real.log 2)*(Real.sqrt x)^2 := by ring
          _ = _ := by rw [rootSq]
  exact (capped_prime_power_band_count Q N n1 hQ).trans
    ((add_le_add_left err _).trans_eq (by change _ = _; dsimp only [x]; ring))


/-- §4 (8): the dyadic reciprocal sieve budget is the sum of a
harmonic term and a linear term in the number of short scales. -/
theorem capped_short_dyadic_harmonic (U J : ℕ) (hu : 2≤U) :
    (∑ i ∈ Icc 1 J, 1/Real.log ((min U ((2:ℕ)^i) : ℕ):ℝ)) ≤
      (1+Real.log (J:ℝ))/Real.log 2+(J:ℝ)/Real.log U := by
  have lu : 0<Real.log (U:ℝ) := Real.log_pos (by exact_mod_cast (show 1<U by omega))
  have l2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have each (i : ℕ) (hi : i ∈ Icc 1 J) :
      1/Real.log ((min U ((2:ℕ)^i) : ℕ):ℝ) ≤
        (1/(i:ℝ))/Real.log 2+1/Real.log U := by
    have ip : (0:ℝ) < i := Nat.cast_pos.mpr (mem_Icc.mp hi).1
    rcases le_total U ((2:ℕ)^i) with a | b
    · rw [min_eq_left a]
      exact le_add_of_nonneg_left (by positivity)
    · rw [min_eq_right b,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
      rw [← div_div]
      exact le_add_of_nonneg_right (by positivity)
  have harmon : (∑ i ∈ Icc 1 J, (1:ℝ)/i) ≤ 1+Real.log (J:ℝ) := by
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
      using harmonic_le_one_add_log J
  calc
    _ ≤ ∑ i ∈ Icc 1 J, ((1/(i:ℝ))/Real.log 2+1/Real.log U) := sum_le_sum each
    _ = (∑ i ∈ Icc 1 J, 1/(i:ℝ))/Real.log 2+(J:ℝ)/Real.log U := by
      rw [sum_add_distrib,sum_div,sum_const,nsmul_eq_mul,Nat.card_Icc]
      have h : J+1-1=J := by omega
      simp only [h, Nat.add_sub_cancel] <;> ring
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_right harmon l2.le) _


/-- §4 (8), bottom dyadic bucket: quotients shorter than two do not
require a sieve. Exact integer endpoints give at most three positions. -/
theorem capped_actual_forbidden_tiny_power (s M k U p j : ℕ)
    (kp : 0<k) (pp : p.Prime) (cop : k.Coprime (p^j))
    (len : (M:ℝ)/↑(k*p^j) ≤ 2) :
    ((cappedActualExactBank s M k U).filter (fun b => p^j ∣ b)).card ≤ 3 := by
  let q := p^j
  let K := k*q
  have Kp : 0<K := Nat.mul_pos kp (pow_pos pp.pos _)
  have Kr : (0:ℝ)<K := Nat.cast_pos.mpr Kp
  let F := (cappedActualExactBank s M k U).filter (fun b => q ∣ b)
  let J := Ioc (s/K) ((s+M)/K)
  have dvd (b : ℕ) (hb : b ∈ F) : K ∣ b := by
    obtain ⟨hb,qb⟩ := mem_filter.mp hb
    exact cop.mul_dvd_of_dvd_of_dvd (mem_filter.mp hb).2.1 qb
  have hinj : Set.InjOn (fun b => b/K) (↑F : Set ℕ) := by
    intro a ha b hb eq
    calc
      a = a/K*K := (Nat.div_mul_cancel (dvd a ha)).symm
      _ = b/K*K := congrArg (·*K) eq
      _ = b := Nat.div_mul_cancel (dvd b hb)
  have hmap : ∀ b ∈ F, b/K ∈ J := by
    intro b hb
    have bw := (mem_filter.mp (mem_filter.mp hb).1).1
    have h := mem_Ioc.mp bw
    refine mem_Ioc.mpr ⟨?_,Nat.div_le_div_right h.2⟩
    by_contra! hle
    have a := Nat.mul_le_mul_right K hle
    have bEq := Nat.div_mul_cancel (dvd b hb)
    have sBound := Nat.div_mul_le_self s K
    omega
  have card : F.card ≤ J.card := card_le_card_of_injOn (fun b => b/K) hmap hinj
  have nle : (s+M)/K ≥ s/K := Nat.div_le_div_right (by omega)
  have floor_hi : (((s+M)/K:ℕ):ℝ) ≤ ((s:ℝ)+M)/K := by
    apply (le_div_iff₀ Kr).mpr
    exact_mod_cast Nat.div_mul_le_self (s+M) K
  have floor_lo : (s:ℝ)/K < (s/K:ℕ)+1 := by
    apply (div_lt_iff₀ Kr).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul Kp).mp (Nat.lt_succ_self (s/K))
  have gap : ((s:ℝ)+M)/K-(s:ℝ)/K ≤ 2 := by rw [add_div]; linarith only [len]
  have z : (((s+M)/K:ℕ):ℝ)-((s/K:ℕ):ℝ) ≤ 3 := by
    linarith only [floor_hi,floor_lo,gap]
  have top : (J.card:ℝ) ≤ 3 := by
    rw [show J.card = (s+M)/K-s/K from Nat.card_Ioc _ _,Nat.cast_sub nle]
    exact z
  exact card.trans (by exact_mod_cast top)


/-- §4 (8): summing all dyadic short forbidden-power buckets above
length two. The assumption on N is the explicit finite form of the
source's log(H/2^i) comparable to log H. -/
theorem capped_actual_forbidden_short_sum (s M k U J : ℕ) (Q : Finset (ℕ×ℕ))
    (kp : 0<k) (hu : 2≤U)
    (qdata : ∀ u ∈ Q, u.1.Prime ∧ U<u.1 ∧ 0<u.2 ∧ k.Coprime (u.1^u.2) ∧
      (2:ℝ) ≤ (M:ℝ)/↑(k*(u.1^u.2))) :
    let H := (M:ℝ)/k
    let i := fun u : ℕ×ℕ => Nat.log 2 ⌊(M:ℝ)/↑(k*(u.1^u.2))⌋₊
    let N := fun i : ℕ => ⌊H/(2:ℝ)^i⌋₊
    let P := 6+2*Real.log 4+16/Real.log 2
    1<H → (∀ u ∈ Q, i u≤J ∧ Real.log H ≤ 4*Real.log (N (i u):ℝ)) →
    ((Q.biUnion (fun u => (cappedActualExactBank s M k U).filter
        (fun b => u.1^u.2 ∣ b))).card:ℝ) ≤
      (576*P*H/Real.log H)*((1+Real.log (J:ℝ))/Real.log 2+(J:ℝ)/Real.log U) := by
  classical
  intro H i N P hH sizes
  have lH : 0<Real.log H := Real.log_pos hH
  let W := fun j : ℕ => min U (2^j)
  have i1 (u : ℕ×ℕ) (uq : u ∈ Q) : 1 ≤ i u := Nat.log_pos (by decide : 1<2)
    (Nat.le_floor (qdata u uq).2.2.2.2)
  have hsub : Q.image i ⊆ Icc 1 J := by
    intro j hj
    obtain ⟨u,uh,rfl⟩ := mem_image.mp hj
    exact mem_Icc.mpr ⟨i1 u uh,(sizes u uh).1⟩
  let F := fun j : ℕ => (6+2*Real.log 4)*(N j:ℝ)/Real.log (N j:ℝ)+
    ((N j).sqrt:ℝ)*Nat.log 2 (N j)
  let A := fun j : ℕ => 72*(2:ℝ)^(j+1)/Real.log (W j:ℝ)
  let K := 576*P*H/Real.log H
  have Ppos : 0<P := by
    unfold P
    have l2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
    have l4 : 0<Real.log (4:ℝ) := Real.log_pos (by norm_num)
    positivity
  have each (j : ℕ) (hj : j ∈ Q.image i) : F j*A j ≤ K*(1/Real.log (W j:ℝ)) := by
    obtain ⟨u,uh,rfl⟩ := mem_image.mp hj
    let j := i u
    have hlog : Real.log H ≤ 4*Real.log (N j:ℝ) := (sizes u uh).2
    have nlog : 0<Real.log (N j:ℝ) := by linarith only [hlog,lH]
    have w2 : 2≤W j := le_min hu (by
      simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℕ)≤2) (i1 u uh) :
        (2:ℕ)^1≤2^j))
    have wlog : 0<Real.log (W j:ℝ) := Real.log_pos (by exact_mod_cast (show 1<W j by omega))
    have power : 0<(2:ℝ)^j := by positivity
    have floor : (N j:ℝ) ≤ H/(2:ℝ)^j := Nat.floor_le (by positivity)
    have reciprocal : 1/Real.log (N j:ℝ) ≤ 4/Real.log H := by
      exact (div_le_div_iff₀ nlog lH).mpr (by linarith only [hlog])
    have cost : P*(N j:ℝ)/Real.log (N j:ℝ) ≤ P*(H/(2:ℝ)^j)*(4/Real.log H) := by
      rw [div_eq_mul_inv,← one_div]
      exact mul_le_mul (mul_le_mul_of_nonneg_left floor Ppos.le) reciprocal (by positivity) (by positivity)
    have nx : (1:ℝ)<N j := (Real.log_pos_iff (Nat.cast_nonneg _)).mp nlog
    have nx' : 1<N j := by exact_mod_cast nx
    have coarse : F j ≤ P*(N j:ℝ)/Real.log (N j:ℝ) := by
      have err := capped_prime_power_higher_level_error (N j) nx'
      exact (add_le_add_left err _).trans_eq (by dsimp only [P,F]; ring)
    have cancel : (P*(H/(2:ℝ)^j)*(4/Real.log H))*A j = K*(1/Real.log (W j:ℝ)) := by
      unfold A K
      rw [pow_succ]
      field_simp [power.ne',lH.ne',wlog.ne']
      <;> ring
    exact (mul_le_mul_of_nonneg_right (coarse.trans cost) (by unfold A; positivity)).trans_eq cancel
  have weights (j : ℕ) (hj : j ∈ Icc 1 J) (_ : j ∉ Q.image i) :
      0 ≤ 1/Real.log (W j:ℝ) := by
    have w2 : 2≤W j := le_min hu (by
      simpa only [pow_one] using (pow_le_pow_right₀ (by norm_num : (1:ℕ)≤2) (mem_Icc.mp hj).1 :
        (2:ℕ)^1≤2^j))
    exact div_nonneg zero_le_one (Real.log_pos (by exact_mod_cast (show 1<W j by omega))).le
  have bound := capped_actual_forbidden_dyadic_sum s M k U Q kp hu qdata
  refine bound.trans ?_
  calc
    _ ≤ ∑ j ∈ Q.image i, K*(1/Real.log (W j:ℝ)) := sum_le_sum each
    _ = K*(∑ j ∈ Q.image i, 1/Real.log (W j:ℝ)) := (mul_sum _ _ _).symm
    _ ≤ K*(∑ j ∈ Icc 1 J, 1/Real.log (W j:ℝ)) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub weights) (by unfold K; positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left (capped_short_dyadic_harmonic U J hu) (by unfold K; positivity)

/-- For every actual short bucket the floored prime-power cutoff has
logarithm comparable to that of the initial bank. -/
theorem capped_short_bucket_log_floor (H Hstar : ℝ) (i : ℕ)
    (hH : 16 ≤ H) (hi : (2:ℝ)^i ≤ Hstar) (hs : Hstar ≤ Real.sqrt H) :
    Real.log H ≤ 4*Real.log (⌊H/(2:ℝ)^i⌋₊:ℕ) := by
  let N := ⌊H/(2:ℝ)^i⌋₊
  have H0 : 0 ≤ H := by linarith
  have R : 4 ≤ Real.sqrt H := by exact Real.le_sqrt_of_sq_le (by linarith)
  have lower : Real.sqrt H ≤ H/(2:ℝ)^i := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact (mul_le_mul_of_nonneg_left (hi.trans hs) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt H0)
  have floor := Nat.lt_floor_add_one (H/(2:ℝ)^i)
  change H/(2:ℝ)^i < (N:ℝ)+1 at floor
  have N2 : (2:ℝ) ≤ N := by linarith
  have N0 : (0:ℝ) < N := by linarith
  have sqrtle : Real.sqrt H ≤ (N:ℝ)^2 := by
    have HN : Real.sqrt H ≤ 2*(N:ℝ) := by linarith
    have nn := mul_le_mul_of_nonneg_right N2 N0.le
    exact HN.trans (by simpa [pow_two] using nn)
  have e : H ≤ (N:ℝ)^4 := by
    calc
      H = (Real.sqrt H)^2 := (Real.sq_sqrt H0).symm
      _ ≤ ((N:ℝ)^2)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) sqrtle 2
      _ = _ := by ring
  have res := Real.log_le_log (show 0 < H by linarith) e
  rw [Real.log_pow] at res
  simpa only [Nat.cast_ofNat,N] using res

/-- §4 (8), all short quotients of length at least one, with their
harmonic expense and an explicit bottom-bucket allowance. -/
theorem capped_actual_forbidden_short_banks (s M k U : ℕ) (Hstar : ℝ) (Q : Finset (ℕ×ℕ))
    (kp : 0<k) (hu : 2≤U)
    (qdata : ∀ u ∈ Q, u.1.Prime ∧ U<u.1 ∧ 0<u.2 ∧ k.Coprime (u.1^u.2) ∧
      1 ≤ (M:ℝ)/↑(k*(u.1^u.2)) ∧ (M:ℝ)/↑(k*(u.1^u.2)) ≤ Hstar) :
    let H := (M:ℝ)/k
    let J := Nat.log 2 ⌊Hstar⌋₊
    let P := 6+2*Real.log 4+16/Real.log 2
    16≤H → Hstar≤Real.sqrt H →
    ((Q.biUnion (fun u => (cappedActualExactBank s M k U).filter
        (fun b => u.1^u.2 ∣ b))).card:ℝ) ≤
      (12*P*H/Real.log H) +
        (576*P*H/Real.log H)*((1+Real.log (J:ℝ))/Real.log 2+(J:ℝ)/Real.log U) := by
  classical
  intro H J P hH Hs
  let F := fun u : ℕ×ℕ => (cappedActualExactBank s M k U).filter (fun b => u.1^u.2 ∣ b)
  let small (u : ℕ×ℕ) := (M:ℝ)/↑(k*(u.1^u.2)) ≤ 2
  let A := Q.filter small
  let B := Q.filter (fun u => ¬small u)
  have As : A⊆Q := filter_subset _ _
  have Bs : B⊆Q := filter_subset _ _
  have hp : 0<H := by linarith
  have kr : (0:ℝ)<k := Nat.cast_pos.mpr kp
  have PP : 0≤P := by
    unfold P
    have a : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
    have b : 0<Real.log (4:ℝ) := Real.log_pos (by norm_num)
    positivity
  let N := ⌊H⌋₊
  have n2 : 2≤N := Nat.le_floor (show (2:ℝ)≤H by linarith)
  have nlog : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have floorLog : Real.log H ≤ 4*Real.log (N:ℝ) := by
    have h := capped_short_bucket_log_floor H 1 0 hH (by norm_num)
      (Real.le_sqrt_of_sq_le (by linarith : (1:ℝ)^2≤H))
    simpa [N] using h
  have each (u : ℕ×ℕ) (uh : u ∈ A) : (F u).card ≤ 3 := by
    obtain ⟨pp,_,_,cop,_,_⟩ := qdata u (As uh)
    exact capped_actual_forbidden_tiny_power s M k U u.1 u.2 kp pp cop (mem_filter.mp uh).2
  have qN (u : ℕ×ℕ) (uh : u∈A) : u.1.Prime ∧ 0<u.2 ∧ u.1^u.2≤N := by
    obtain ⟨pp,_,jp,_,lo,_⟩ := qdata u (As uh)
    refine ⟨pp,jp,?_⟩
    have qr : 0<(u.1:ℝ)^u.2 := pow_pos (Nat.cast_pos.mpr pp.pos) _
    apply Nat.le_floor
    rw [Nat.cast_pow]
    apply (le_div_iff₀ kr).mpr
    push_cast at lo
    have h := (le_div_iff₀ (mul_pos kr qr)).mp lo
    simpa only [one_mul,mul_one,mul_comm] using h
  have cardA := capped_prime_power_band_count_log A N (by omega) qN
  have boost : 1/Real.log (N:ℝ) ≤ 4/Real.log H := by
    exact (div_le_div_iff₀ nlog (Real.log_pos (by linarith))).mpr
      (by linarith only [floorLog])
  have card' : (A.card:ℝ) ≤ 4*P*H/Real.log H := by
    have Nle : (N:ℝ)≤H := Nat.floor_le hp.le
    have h := mul_le_mul (mul_le_mul_of_nonneg_left Nle PP) boost (by positivity) (by positivity)
    refine cardA.trans ?_
    convert h using 1 <;> unfold P <;> ring
  have costA : ((A.biUnion F).card:ℝ) ≤ 12*P*H/Real.log H := by
    have cc : (A.biUnion F).card ≤ ∑ _u ∈ A, 3 := card_biUnion_le.trans (sum_le_sum each)
    have x : ((A.biUnion F).card:ℝ) ≤ 3*(A.card:ℝ) := by exact_mod_cast (by simpa [mul_comm] using cc)
    exact x.trans ((mul_le_mul_of_nonneg_left card' (by norm_num : (0:ℝ)≤3)).trans_eq (by ring))
  have dataB (u : ℕ×ℕ) (uh : u∈B) :
      u.1.Prime ∧ U<u.1 ∧ 0<u.2 ∧ k.Coprime (u.1^u.2) ∧
        (2:ℝ) ≤ (M:ℝ)/↑(k*(u.1^u.2)) := by
    obtain ⟨pp,ul,jp,cop,_,_⟩ := qdata u (Bs uh)
    exact ⟨pp,ul,jp,cop,(lt_of_not_ge (mem_filter.mp uh).2).le⟩
  have costB : ((B.biUnion F).card:ℝ) ≤
      (576*P*H/Real.log H)*((1+Real.log (J:ℝ))/Real.log 2+(J:ℝ)/Real.log U) := by
    apply capped_actual_forbidden_short_sum s M k U J B kp hu dataB (by linarith)
    intro u uh
    let i := Nat.log 2 ⌊(M:ℝ)/↑(k*(u.1^u.2))⌋₊
    let x := (M:ℝ)/↑(k*(u.1^u.2))
    have q2 : (2:ℝ)≤x := (dataB u uh).2.2.2.2
    have x2 : 2≤⌊x⌋₊ := Nat.le_floor q2
    have pow_le : (2:ℕ)^i≤⌊x⌋₊ := Nat.pow_log_le_self 2 (x := ⌊x⌋₊) (by omega)
    have pow_le' : (2:ℝ)^i≤x :=
      (show (2:ℝ)^i≤(⌊x⌋₊:ℝ) by exact_mod_cast pow_le).trans (Nat.floor_le (by linarith))
    have upper : x ≤ Hstar := (qdata u (Bs uh)).2.2.2.2.2
    have pow' : (↑((2:ℕ)^i):ℝ) ≤ Hstar := by
      push_cast
      exact pow_le'.trans upper
    have iJ : i≤J := Nat.le_log_of_pow_le (by decide : 1<2)
      (Nat.le_floor (n := (2:ℕ)^i) pow')
    exact ⟨iJ,capped_short_bucket_log_floor H Hstar i hH (pow_le'.trans upper) Hs⟩
  have sub : Q.biUnion F ⊆ (A.biUnion F)∪(B.biUnion F) := by
    intro b hb
    obtain ⟨u,uh,har⟩ := mem_biUnion.mp hb
    by_cases h : small u
    · exact mem_union_left _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨uh,h⟩,har⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨uh,h⟩,har⟩)
  have hs : ((Q.biUnion F).card:ℝ) ≤ ((A.biUnion F).card:ℝ)+(B.biUnion F).card := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  exact hs.trans (add_le_add costA costB)


/-- Predecessor §4 (8): the exact valuation bank loses no more than
the long reciprocal expense and the short dyadic expense.  The original
divisor's exterior prime exclusions are retained in the lower bound. -/
theorem capped_actual_forbidden_bank_lower (s M k U : ℕ) (ell Hstar : ℝ)
    (Q : Finset (ℕ×ℕ)) (kp : 0<k) (hu : 2≤U)
    (vl : 20≤Real.log (U:ℝ)) (el : 21≤ell)
    (length : Real.exp (200*ell*Real.log (U:ℝ)) ≤ (M:ℝ)/k)
    (qdata : ∀ u ∈ Q, u.1.Prime ∧ U<u.1 ∧ 0<u.2 ∧ k.Coprime (u.1^u.2) ∧
      1 ≤ (M:ℝ)/↑(k*(u.1^u.2):ℕ)) :
    let H := (M:ℝ)/k
    let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let α := 5*Real.exp (9/10)*Real.exp (-90*ell)
    let R := k.primeFactors\primesTo U
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let J := Nat.log 2 ⌊Hstar⌋₊
    let P := 6+2*Real.log 4+16/Real.log 2
    let small := 12*P*H/Real.log H+
      (576*P*H/Real.log H)*((1+Real.log (J:ℝ))/Real.log 2+(J:ℝ)/Real.log U)
    let B := cappedActualExactBank s M k U
    let T := B.filter (fun b => ∀ u ∈ Q, ¬u.1^u.2 ∣ b)
    16≤H → (U:ℝ)≤Hstar → Hstar≤Real.sqrt H →
    (1-α)*(H*V)-((H+1)*(∑ p ∈ R, 1/(p:ℝ))+(R.card:ℝ))-
      72*C*(H*V)*(∑ u ∈ Q, 1/((u.1^u.2:ℕ):ℝ))-small ≤ (T.card:ℝ) := by
  classical
  intro H V α R C J P small B T hH ul hs
  let F := fun u : ℕ×ℕ => B.filter (fun b => u.1^u.2 ∣ b)
  let A := Q.filter (fun (u : ℕ×ℕ) => (M:ℝ)/↑(k*(u.1^u.2):ℕ) ≤ Hstar)
  let G := Q.filter (fun (u : ℕ×ℕ) => ¬((M:ℝ)/↑(k*(u.1^u.2):ℕ) ≤ Hstar))
  have As : A⊆Q := filter_subset _ _
  have Gs : G⊆Q := filter_subset _ _
  have ca : ((A.biUnion F).card:ℝ) ≤ small := by
    apply capped_actual_forbidden_short_banks s M k U Hstar A kp hu _ hH hs
    intro u uh
    obtain ⟨pp,up,jp,cop,len⟩ := qdata u (As uh)
    exact ⟨pp,up,jp,cop,len,(mem_filter.mp uh).2⟩
  have Pzero : 0≤72*C*(H*V) := by
    unfold C H V
    apply mul_nonneg (by positivity)
    apply mul_nonneg (by positivity)
    apply prod_nonneg
    intro p hp
    have pr := (mem_filter.mp hp).2
    have lo : (1:ℝ)≤p := by exact_mod_cast pr.one_lt.le
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr lo)
  have cg : ((G.biUnion F).card:ℝ) ≤ 72*C*(H*V)*(∑ u ∈ Q, 1/((u.1^u.2:ℕ):ℝ)) := by
    have b : ((G.biUnion F).card:ℝ) ≤ ∑ u ∈ G, ((F u).card:ℝ) :=
      by exact_mod_cast (card_biUnion_le : (G.biUnion F).card ≤ _)
    have each (u : ℕ×ℕ) (uh : u ∈ G) :
        ((F u).card:ℝ) ≤ 72*C*(H*V)*(1/((u.1^u.2:ℕ):ℝ)) := by
      obtain ⟨pp,up,_,cop,_⟩ := qdata u (Gs uh)
      have hl := lt_of_not_ge (mem_filter.mp uh).2
      exact capped_actual_forbidden_long_power s M k U u.1 u.2 kp pp up cop hu (ul.trans hl.le)
    refine b.trans ((sum_le_sum each).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg Gs
      (fun _ _ _ => by positivity)) Pzero
  have sub : B ⊆ T ∪ ((A.biUnion F)∪(G.biUnion F)) := by
    intro b hb
    by_cases h : ∀ u ∈ Q, ¬u.1^u.2 ∣ b
    · exact mem_union_left _ (mem_filter.mpr ⟨hb,h⟩)
    push_neg at h
    obtain ⟨u,uh,hd⟩ := h
    have f : b ∈ F u := mem_filter.mpr ⟨hb,hd⟩
    by_cases hq : (M:ℝ)/↑(k*(u.1^u.2):ℕ) ≤ Hstar
    · exact mem_union_right _ (mem_union_left _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨uh,hq⟩,f⟩))
    · exact mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨uh,hq⟩,f⟩))
  have card : (B.card:ℝ) ≤ (T.card:ℝ)+((A.biUnion F).card:ℝ)+((G.biUnion F).card:ℝ) := by
    have top := (card_le_card sub).trans ((card_union_le _ _).trans
      (add_le_add_left (card_union_le _ _) T.card))
    exact_mod_cast (top.trans_eq (Nat.add_assoc _ _ _).symm)
  have base := (capped_actual_exact_bank_bounds s M k U ell kp hu vl el length).1
  change (1-α)*(H*V)-((H+1)*(∑ p ∈ R, 1/(p:ℝ))+(R.card:ℝ)) ≤ (B.card:ℝ) at base
  have expense := add_le_add ca cg
  have all := base.trans (card.trans (by
    linarith only [expense] : (T.card:ℝ)+((A.biUnion F).card:ℝ)+((G.biUnion F).card:ℝ) ≤
      (T.card:ℝ)+small+72*C*(H*V)*(∑ u ∈ Q, 1/((u.1^u.2:ℕ):ℝ))))
  linarith only [all]


/-- Predecessor §4 (8): the short loss, divided by the reference
bank mass, is controlled by the already verified adaptive budget
`ell^2 * D * V / L`. This inequality does not use a relative short-bank
count. -/
theorem capped_actual_short_loss_budget (H V D L ell : ℝ) (U J : ℕ)
    (hu : 2≤U) (hp : 0<H) (hlog : 0<Real.log H) (Lp : 0<L)
    (e1 : 1≤ell) (eD : ell≤D) (Vup : Real.log (U:ℝ)≤V)
    (loglog : Real.log (Real.log (U:ℝ))≤D)
    (long : L/(4*ell^2)≤Real.log H)
    (jbound : (J:ℝ)≤400*ell*Real.log (U:ℝ)/Real.log 2) :
    let Pu := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let P := 6+2*Real.log 4+16/Real.log 2
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let K := (48*P+2304*P*(Real.log (400/Real.log 2)+403)/Real.log 2)*C
    12*P*H/Real.log H+
      (576*P*H/Real.log H)*((1+Real.log (J:ℝ))/Real.log 2+(J:ℝ)/Real.log U) ≤
      K*(ell^2*D*V/L)*(H*Pu) := by
  intro Pu P C K
  have lu : 0<Real.log (U:ℝ) := Real.log_pos (by exact_mod_cast (show 1<U by omega))
  have l2 : 0<Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have l4 : 0<Real.log (4:ℝ) := Real.log_pos (by norm_num)
  have l2u : Real.log (2:ℝ)≤1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have ep : 0<ell := zero_lt_one.trans_le e1
  have D1 : 1≤D := e1.trans eD
  have Dp : 0<D := zero_lt_one.trans_le D1
  have Pp : 0≤P := by unfold P; positivity
  have cp : 0≤C := (Real.exp_pos _).le
  let k := Real.log (400/Real.log 2)
  have kn : 0≤k := Real.log_nonneg ((le_div_iff₀ l2).mpr (by linarith only [l2u]))
  have Jlog : Real.log (J:ℝ) ≤ k+Real.log ell+Real.log (Real.log (U:ℝ)) := by
    by_cases h : J=0
    · rw [h,Nat.cast_zero,Real.log_zero]
      by_cases hU : 1 ≤ Real.log (U:ℝ)
      · exact add_nonneg (add_nonneg kn (Real.log_nonneg e1)) (Real.log_nonneg hU)
      · have hb := Real.log_le_log lu (show Real.log (U:ℝ) ≤ 1 by linarith)
        have lower : (1:ℝ) ≤ 400/Real.log 2 * Real.log (U:ℝ) := by
          have h := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ (U:ℝ) by exact_mod_cast hu)
          have v := mul_le_mul_of_nonneg_left h (show 0≤400/Real.log 2 by positivity)
          refine le_trans ?_ v
          rw [div_mul_cancel₀ _ l2.ne']
          norm_num
        have le := Real.log_nonneg (one_le_mul_of_one_le_of_one_le lower e1)
        rw [Real.log_mul (by positivity) ep.ne',Real.log_mul (by positivity) lu.ne'] at le
        linarith only [le]
    · have hJ : (0:ℝ)<J := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
      have j := Real.log_le_log hJ jbound
      have eq : 400*ell*Real.log (U:ℝ)/Real.log 2=(400/Real.log 2)*ell*Real.log (U:ℝ) := by ring
      rw [eq,Real.log_mul (by positivity) lu.ne',Real.log_mul (by positivity) ep.ne'] at j
      exact j
  have logJ : 1+Real.log (J:ℝ) ≤ (k+3)*D := by
    have le := Real.log_le_sub_one_of_pos ep
    nlinarith only [Jlog,loglog,le,eD,D1,mul_nonneg kn (sub_nonneg.mpr D1)]
  have tJ : (J:ℝ)/Real.log U ≤ (400*D)/Real.log 2 := by
    apply (div_le_iff₀ lu).mpr
    have h := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left eD (by norm_num : (0:ℝ)≤400)) lu.le) l2.le
    exact jbound.trans (h.trans_eq (by ring))
  have harm : (1+Real.log (J:ℝ))/Real.log 2+(J:ℝ)/Real.log U ≤
      (k+403)*D/Real.log 2 := by
    have a := div_le_div_of_nonneg_right logJ l2.le
    exact (add_le_add a tJ).trans_eq (by ring)
  have inverseH : 1/Real.log H ≤ 4*ell^2/L := by
    apply (div_le_div_iff₀ hlog Lp).mpr
    have h := (div_le_iff₀ (by positivity : 0<4*ell^2)).mp long
    nlinarith only [h]
  have Vp : 0 < V := lu.trans_le Vup
  have mu : 1 ≤ (C*Pu)*V := by
    have h := (div_le_iff₀ lu).mp (prime_mertens_product_lower U hu)
    have nonneg : 0≤C*Pu := (show 0≤1/Real.log (U:ℝ) by positivity).trans
      (prime_mertens_product_lower U hu)
    exact h.trans (mul_le_mul_of_nonneg_left Vup nonneg)
  have main : H/Real.log H ≤ (4*(C*Pu)*(ell^2*D*V/L)*H)/D := by
    have bound := mul_le_mul_of_nonneg_left inverseH hp.le
    have k := mul_le_mul_of_nonneg_left mu (show 0≤4*ell^2/L*H by positivity)
    rw [div_eq_mul_inv, ← one_div]
    apply bound.trans
    calc
      _ = 4*ell^2/L*H*1 := by ring
      _ ≤ _ := k
      _ = _ := by field_simp [Dp.ne']; ring
  have first : 12*P*H/Real.log H ≤ 48*P*C*(ell^2*D*V/L)*(H*Pu) := by
    have base := mul_le_mul_of_nonneg_left main (show 0≤12*P by positivity)
    have d : 1/D≤1 := (div_le_iff₀ Dp).mpr (by simpa only [one_mul] using D1)
    have eq : 12*P*(4*(C*Pu)*(ell^2*D*V/L)*H/D)=
        (48*P*C*(ell^2*D*V/L)*(H*Pu))*(1/D) := by ring
    have Pu0 : 0≤Pu := by
      unfold Pu
      apply prod_nonneg
      intro p hp
      have pp : p.Prime := (mem_filter.mp hp).2
      have p1 : (1:ℝ)≤p := by exact_mod_cast pp.one_lt.le
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr p1)
    have e : 0≤48*P*C*(ell^2*D*V/L)*(H*Pu) := by positivity
    rw [eq] at base
    exact (by simpa only [mul_div_assoc] using base : 12*P*H/Real.log H ≤ _).trans
      ((mul_le_mul_of_nonneg_left d e).trans_eq (mul_one _))
  have second : (576*P*H/Real.log H)*((1+Real.log (J:ℝ))/Real.log 2+(J:ℝ)/Real.log U) ≤
      (2304*P*(k+403)/Real.log 2)*C*(ell^2*D*V/L)*(H*Pu) := by
    have a : 576*P*H/Real.log H ≤ 576*P*(4*(C*Pu)*(ell^2*D*V/L)*H/D) := by
      simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left main (show 0≤576*P by positivity)
    have r := mul_le_mul a harm (by
      have logJ0 := Real.log_natCast_nonneg J
      positivity) (le_trans (by positivity) a)
    convert r using 1
    field_simp [Dp.ne']; ring
  exact (add_le_add first second).trans_eq (by unfold K k; ring)


end
end Erdos708
