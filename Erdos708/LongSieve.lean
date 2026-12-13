import Erdos708.SieveRelative

namespace Erdos708
open Finset Real

private theorem card_log (P : Finset ℕ) (A : ℝ)
    (h : ∀ p ∈ P, p.Prime ∧ log p ≤ A) : (P.card:ℝ) ≤ exp A := by
  have sub : P ⊆ Icc 1 ⌊exp A⌋₊ := by
    intro p hp
    obtain ⟨pr,l⟩ := h p hp
    exact mem_Icc.mpr ⟨pr.pos,Nat.le_floor ((log_le_iff_le_exp
      (by exact_mod_cast pr.pos : (0:ℝ)<p)).mp l)⟩
  have c := card_le_card sub
  simp at c
  exact (Nat.cast_le.mpr c).trans (Nat.floor_le (exp_pos A).le)

private theorem small_mass (Q : Finset ℕ) (D A : ℝ)
    (large : exp 10000 ≤ D) (upper : A ≤ exp D)
    (h : ∀ p ∈ Q, p.Prime ∧ log p ≤ A) : reciprocalMass Q ≤ 3*D := by
  have dd : 10001 ≤ D := by linarith [add_one_le_exp 10000]
  let V := Q.filter fun p : ℕ => log p ≤ 10000
  let W := Q.filter fun p : ℕ => ¬log p ≤ 10000
  have a : reciprocalMass V ≤ D := by
    have c := card_log V 10000 (fun p hp =>
      ⟨(h p (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩)
    refine le_trans ?_ (c.trans large)
    unfold reciprocalMass
    rw [show (V.card:ℝ) = ∑ _ ∈ V, (1:ℝ) by simp]
    exact sum_le_sum fun p hp => by
      have e : (1:ℝ) ≤ p := by exact_mod_cast (h p (mem_filter.mp hp).1).1.pos
      exact (div_le_one (by linarith)).mpr e
  have b : reciprocalMass W ≤ 3*(D/2) := by
    apply sieve_band_mass W 10000 (D/2) le_rfl (by linarith)
    intro p hp
    obtain ⟨g,l⟩ := mem_filter.mp hp
    rw [show 2*(D/2) = D by ring]
    exact ⟨(h p g).1,lt_of_not_ge l, ((h p g).2.trans upper).trans
      (le_mul_of_one_le_left (exp_pos _).le (by norm_num))⟩
  have e : reciprocalMass V + reciprocalMass W = reciprocalMass Q :=
    sum_filter_add_sum_filter_not Q (fun p : ℕ => log p ≤ 10000) (fun p => (1:ℝ)/p)
  linarith

private theorem trunc_cost (P : Finset ℕ) (A : ℝ) (big : 10000 ≤ A)
    (h : ∀ p ∈ P, p.Prime ∧ log p ≤ A) (T : ℝ) (tp : 1 ≤ T) :
    ((P.card:ℝ)+1)^⌈100*T⌉₊ ≤ exp (103*T*A) := by
  have bound : (P.card:ℝ)+1 ≤ exp (A+1) := by
    rw [exp_add]
    nlinarith [card_log P A h,add_one_le_exp A,add_one_le_exp 1]
  have u : (⌈100*T⌉₊:ℝ) < 100*T+1 := Nat.ceil_lt_add_one (by linarith)
  refine (pow_le_pow_left₀ (by positivity) bound _).trans ?_
  rw [← exp_nat_mul,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right (show (⌈100*T⌉₊:ℝ) ≤ 101*T by linarith)
    (show 0 ≤ A+1 by linarith)]

/-- Anchor report (3). B = log U, A = B/D², T = log D.
A prefix d accounts for passing to a quotient window of length M/d. -/
theorem long_window_sieve (s M d : ℕ) (Q P : Finset ℕ) (D A B : ℝ)
    (dp : 0 < d) (large : exp 10000 ≤ D) (lo : 10000 ≤ A)
    (scale : B = A*D^2) (upper : B ≤ exp D)
    (small : ∀ q ∈ Q, q.Prime ∧ log q ≤ A)
    (band : ∀ p ∈ P, p.Prime ∧ A < log p ∧ log p ≤ B)
    (dq : ∀ q ∈ Q, Nat.Coprime d q) (cd : ∀ p ∈ P, Nat.Coprime d p)
    (length : exp (199*log D*B) ≤ (M:ℝ)/d) :
    |(countLevel (siftRows (siftRows (window s M) Q) P) d : ℝ) -
      M*sieveProd Q (-1)*sieveProd P (-1)/d| ≤
      3*exp (-26*log D)*(M*sieveProd Q (-1)*sieveProd P (-1)/d) := by
  have dd : 10001 ≤ D := by linarith [add_one_le_exp 10000]
  have pos : 0 < D := by linarith
  have tt : 10000 ≤ log D := (le_log_iff_exp_le pos).mpr large
  have ab : A ≤ B := by
    rw [scale]
    nlinarith [mul_nonneg (show 0 ≤ A by linarith)
      (show 0 ≤ D^2-1 by nlinarith)]
  have m := sieve_band_mass P A (log D) lo (by linarith) (by
    rw [two_mul,exp_add,exp_log pos,← sq,← scale]
    exact band)
  have dis : Disjoint P Q := disjoint_left.mpr fun p h g =>
    not_lt_of_ge (small p g).2 (band p h).2.1
  refine relative_window_sieve s M d ⌈100*D⌉₊ ⌈100*log D⌉₊ Q P D (log D) dp
    (fun q h => (small q h).1) (fun p h => (band p h).1) dis dq cd (by linarith)
    (by linarith [log_le_sub_one_of_pos pos]) (small_mass Q D A large (ab.trans upper) small)
    m (Nat.le_ceil _) (Nat.le_ceil _) ?_
  have a := trunc_cost Q A lo small D (by linarith)
  have b := trunc_cost P B (lo.trans ab) (fun p h => ⟨(band p h).1,(band p h).2.2⟩)
    (log D) (by linarith)
  refine (mul_le_mul a b (by positivity) (exp_pos _).le).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right length (exp_pos _).le))
  rw [← exp_add,← exp_add,exp_le_exp]
  have x : 103*D*A ≤ B := by
    rw [scale]
    nlinarith [mul_nonneg (show 0 ≤ A by linarith) (show 0 ≤ D^2-103*D by nlinarith)]
  have y : D ≤ D*A := le_mul_of_one_le_right pos.le (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right tt (show 0 ≤ B by linarith)]


/-- Anchor report, Lemma 1 (3) on a real half-open window (z,z+H].
The two blocks can be any subsets within the indicated bands. -/
theorem real_window_sieve (z H D A B : ℝ) (Q P : Finset ℕ)
    (zp : 0 ≤ z) (large : exp 10000 ≤ D) (lo : 10000 ≤ A)
    (scale : B = A*D^2) (upper : B ≤ exp D)
    (small : ∀ q ∈ Q, q.Prime ∧ log q ≤ A)
    (band : ∀ p ∈ P, p.Prime ∧ A < log p ∧ log p ≤ B)
    (length : exp (200*log D*B) ≤ H) :
    let V := sieveProd Q (-1)*sieveProd P (-1)
    let K := Ioc ⌊z⌋₊ ⌊z+H⌋₊
    |((siftRows (siftRows K Q) P).card:ℝ) - H*V| ≤ 7*exp (-26*log D)*(H*V) := by
  have dd : 10001 ≤ D := by linarith [add_one_le_exp 10000]
  have pos : 0 < D := by linarith
  have tt : 10000 ≤ log D := (le_log_iff_exp_le pos).mpr large
  have bb : 10000 ≤ B := by
    rw [scale]
    exact lo.trans (le_mul_of_one_le_right (by linarith) (by nlinarith))
  have hp := (exp_pos _).trans_le length
  let M := ⌊z+H⌋₊ - ⌊z⌋₊
  have le := Nat.floor_mono (show z ≤ z+H by linarith)
  have eq : (M:ℝ) = (⌊z+H⌋₊:ℝ) - ⌊z⌋₊ := Nat.cast_sub le
  have e : |(M:ℝ)-H| ≤ 1 := by
    rw [eq]
    have a := Nat.floor_le zp
    have b := Nat.floor_le (show 0 ≤ z+H by linarith)
    have c := Nat.lt_floor_add_one z
    have d := Nat.lt_floor_add_one (z+H)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have big : 1 ≤ exp (199*log D*B) := one_le_exp_iff.mpr
    (by have : 0 < B := by linarith
        have : 0 < log D := by linarith
        positivity)
  have m : exp (199*log D*B) ≤ M := by
    have a : 2 ≤ exp (log D*B) := by nlinarith [add_one_le_exp (log D*B)]
    rw [show 200*log D*B = 199*log D*B + log D*B by ring,exp_add] at length
    nlinarith [(abs_le.mp e).1]
  have h := long_window_sieve ⌊z⌋₊ M 1 Q P D A B (by decide) large lo scale upper small band
    (fun _ _ => Nat.coprime_one_left _) (fun _ _ => Nat.coprime_one_left _) (by simpa using m)
  have w : window ⌊z⌋₊ M = Ioc ⌊z⌋₊ ⌊z+H⌋₊ := by
    unfold window M
    rw [Nat.add_sub_of_le le]
  simp [w,countLevel,mul_assoc, -neg_mul] at h
  let V := sieveProd Q (-1)*sieveProd P (-1)
  have vp : 0 ≤ V := by
    apply mul_nonneg <;> apply prod_nonneg
    · intro p hp'
      have pp : (1:ℝ) ≤ p := by exact_mod_cast (small p hp').1.pos
      rw [neg_div,← sub_eq_add_neg]
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr pp)
    · intro p hp'
      have pp : (1:ℝ) ≤ p := by exact_mod_cast (band p hp').1.pos
      rw [neg_div,← sub_eq_add_neg]
      exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr pp)
  have u : 1 ≤ exp (-26*log D)*H := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left length (exp_pos _).le)
    rw [← exp_add,one_le_exp_iff]
    nlinarith
  have h1 : 1 ≤ H := (one_le_exp_iff.mpr (show 0 ≤ 200*log D*B by nlinarith)).trans length
  have v : (M:ℝ) ≤ 2*H := by linarith [(abs_le.mp e).2]
  dsimp only
  refine (abs_sub_le _ ((M:ℝ)*V) _).trans (le_trans (add_le_add h (le_refl _)) ?_)
  rw [← sub_mul,abs_mul,abs_of_nonneg vp]
  change 3 * (exp _ * ((M:ℝ)*V)) + _ ≤ _ * (H*V)
  linarith only [mul_le_mul_of_nonneg_right e vp, mul_le_mul_of_nonneg_right u vp,
    mul_le_mul_of_nonneg_right v (mul_nonneg (exp_pos (-26*log D)).le vp)]

end Erdos708
