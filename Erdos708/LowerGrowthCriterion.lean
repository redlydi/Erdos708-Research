import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Erdos708.Cubic
import Erdos708.BoundedShiftLoad
import Mathlib.Data.Nat.Log

namespace Erdos708
open Finset

/-- Ordered version of the residual long-lcm sum J in §7. Each unordered
pair is counted twice. Numerators are zero or one, proved below. -/
noncomputable def longCollisionMass {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (s : ℕ) (U : Finset Slot) : ℝ :=
  ∑ ij ∈ (compatiblePairs U (slotLabel slots)).filter
    (fun ij => M < (slotLabel slots ij.1).lcm (slotLabel slots ij.2)),
    ((exactList s M (slotLabel slots ij.1) ∩ exactList s M (slotLabel slots ij.2)).card : ℝ) /
      ((exactList s M (slotLabel slots ij.1)).card*(exactList s M (slotLabel slots ij.2)).card)

theorem long_collision_mass_nonneg {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (s : ℕ) (U : Finset Slot) :
    0 ≤ longCollisionMass slots s U := by
  unfold longCollisionMass
  exact sum_nonneg (fun _ _ => by positivity)

/-- Every long-lcm intersection is empty or a singleton. -/
theorem long_exact_intersection_card (s M h k : ℕ)
    (hp : 0<h) (kp : 0<k) (long : M<h.lcm k) :
    (exactList s M h ∩ exactList s M k).card ≤ 1 := by
  have inc : exactList s M h ∩ exactList s M k ⊆
      (window s M).filter (fun b => h∣b ∧ k∣b) := by
    intro b hb
    obtain ⟨hl,kl⟩ := mem_inter.mp hb
    obtain ⟨inI,hd⟩ := mem_filter.mp hl
    exact mem_filter.mpr ⟨inI,hd.1,(mem_filter.mp kl).2.1⟩
  exact (card_le_card inc).trans (by
    simpa [Nat.div_eq_of_lt long] using count_common_multiples s M h k hp kp)

/-- The structural restriction in §7: every remaining long compatible
pair has an additional cofactor slot, not two main/final slots. -/
theorem long_pair_additional {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (i j : Slot)
    (hi : i.1∈A) (hj : j.1∈A) (bounds : ∀ a∈A,0<a ∧ a≤M)
    (mi : 2≤(slotLabel slots i).primeFactors.card)
    (mj : 2≤(slotLabel slots j).primeFactors.card)
    (rel : relevantLabels (slotLabel slots i) (slotLabel slots j))
    (long : M<(slotLabel slots i).lcm (slotLabel slots j)) :
    additionalSlot slots i ∨ additionalSlot slots j := by
  by_cases ai : additionalSlot slots i
  · exact Or.inl ai
  by_cases aj : additionalSlot slots j
  · exact Or.inr aj
  have pos (k : Slot) (hk : k.1∈A) : 0<slotLabel slots k :=
    Nat.pos_of_dvd_of_pos (slotLabel_unitary slots k hk (bounds k.1 hk).1).1
      (bounds k.1 hk).1
  have si := slots.eligible_atoms _ (main_slot_eligible slots i hi ai mi).1
  have sj := slots.eligible_atoms _ (main_slot_eligible slots j hj aj mj).1
  exact (not_lt_of_ge (atom_bounded_lcm_le (pos i hi) (pos j hj) si sj rel.2.2 rel.2.1) long).elim

set_option maxHeartbeats 900000 in
/-- Exact lower-growth criterion, using the actual retained slot family
from trimming and its true long-lcm collision sum. The repair cost of
the long part is bounded by log_2 M, not a divisor-count power. -/
theorem H_le_lower_growth_finite {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (s L B : ℕ)
    (bounds : ∀ a∈A,0<a ∧ a≤M)
    (mp : 0<M) (wp : 0<W) (lp : 0<L) (bp : 0<B)
    (cube : M^2≤L^3) (cofactor : M*A.card≤L*W)
    (space : 4*L*B^2≤M)
    (divisors : ∀ h : ℕ,0<h → h≤M → h.divisors.card≤B) :
    ∃ U ⊆ (A ×ˢ (univ : Finset Bool)).filter
        (fun i => 2≤(slotLabel slots i).primeFactors.card),
      (∀ h, (U.filter (fun i=>slotLabel slots i=h)).card≤(exactList s M h).card) ∧
      (H M A (window s M) : ℝ) ≤
        2*A.card + (8*(A.card:ℝ)*B^2*L/M +
          64*(A.card:ℝ)*B^3*((A.card:ℝ)/W+2*(W:ℝ)/M))*B +
          2*longCollisionMass slots s U * (Nat.log 2 M : ℝ) := by
  classical
  let S := A ×ˢ (univ : Finset Bool)
  let label := slotLabel slots
  let T := S.filter (fun i => 2≤(label i).primeFactors.card)
  obtain ⟨U,ut,fits,ratioLower,loss⟩ := mixed_slots_ready slots s L B bounds mp wp lp bp
    cube cofactor space divisors
  have us : U⊆S := ut.trans (filter_subset _ _)
  have diff : (S \ U).filter (fun i=>2≤(label i).primeFactors.card)=T\U := by
    ext i
    simp [T,and_left_comm,and_comm]
  have range (i : Slot) (hi : i∈S) : 0<label i ∧ label i≤M := by
    have row := (mem_product.mp hi).1
    have ap := (bounds i.1 row).1
    have d := (slotLabel_unitary slots i row ap).1
    exact ⟨Nat.pos_of_dvd_of_pos d ap,(Nat.le_of_dvd ap d).trans (bounds i.1 row).2⟩
  have db (i : Slot) (hi : i∈S) : (label i).divisors.card≤B :=
    divisors _ (range i hi).1 (range i hi).2
  let r := min B (Nat.log 2 M)
  have rank (i : Slot) (hi : i∈S) : (label i).primeFactors.card≤r := by
    have pow := pow_prime_support_le_divisor_count (label i) (range i hi).1
    have h := (pow.trans (db i hi))
    have lt : (label i).primeFactors.card < 2^(label i).primeFactors.card := Nat.lt_two_pow_self
    apply le_min (by omega)
    have d : (label i).divisors.card≤label i := by
      rw [← canonical_divisors_eq _ (range i hi).1]
      exact (card_filter_le _ _).trans_eq (by simp [window])
    exact Nat.le_log_of_pow_le (by decide) (pow.trans (d.trans (range i hi).2))
  let c : ℝ := 1/(2*(B:ℝ))
  have cp : 0<c := by dsimp [c]; positivity
  let n : ℝ := A.card
  have un : (U.card:ℝ)≤2*n := by
    dsimp [n]
    have h : U.card≤2*A.card := (card_le_card us).trans_eq (by simp [S,Nat.mul_comm])
    exact_mod_cast h
  let P := compatiblePairs U label
  let R := fun ij : Slot × Slot =>
    ((exactList s M (label ij.1) ∩ exactList s M (label ij.2)).card:ℝ) /
      ((exactList s M (label ij.1)).card*(exactList s M (label ij.2)).card)
  let G := fun ij : Slot × Slot => (2*((label ij.1).gcd (label ij.2):ℝ)/M)/c^2
  let J := longCollisionMass slots s U
  have jn : 0≤J := long_collision_mass_nonneg slots s U
  have term (ij : Slot × Slot) (hij : ij∈P) :
      R ij ≤ G ij + if M<(label ij.1).lcm (label ij.2) then R ij else 0 := by
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hij).1
    by_cases long : M<(label ij.1).lcm (label ij.2)
    · rw [if_pos long]
      exact le_add_of_nonneg_left (by dsimp [G]; positivity)
    · rw [if_neg long,add_zero]
      exact exactList_collision_short s M (label ij.1) (label ij.2) c mp
        (range _ (us hi)).1 (range _ (us hj)).1 cp (le_of_not_gt long)
        (by simpa [c,div_eq_mul_inv,mul_comm] using ratioLower _ hi)
        (by simpa [c,div_eq_mul_inv,mul_comm] using ratioLower _ hj)
  have gcd := ordered_gcd_budget slots bounds U us B
    (fun i hi=>(mem_filter.mp (ut hi)).2) (fun i hi=>db i (us hi))
  have gcdBound : (∑ ij∈P,((label ij.1).gcd (label ij.2):ℝ))≤
      2*(U.card:ℝ)*B*((M:ℝ)*n+2*(W:ℝ)^2)/W := by
    apply (le_div_iff₀ (by exact_mod_cast wp)).mpr
    rw [mul_comm _ (W:ℝ)]
    dsimp [n]
    exact_mod_cast gcd
  have sumG : (∑ ij∈P,G ij)≤32*n*(B:ℝ)^3*(n/W+2*(W:ℝ)/M) := by
    have e : (∑ ij∈P,G ij) ≤
        (2*((2*(U.card:ℝ)*B*((M:ℝ)*n+2*(W:ℝ)^2))/W)/M)/c^2 := by
      simp only [G,div_eq_mul_inv,← sum_mul,← mul_sum]
      have e := div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left gcdBound (by norm_num : (0:ℝ)≤2))
          (Nat.cast_nonneg M)) (sq_nonneg c)
      simpa only [div_eq_mul_inv] using e
    calc
      _ ≤ (2*((2*(2*n)*B*((M:ℝ)*n+2*(W:ℝ)^2))/W)/M)/c^2 := e.trans (by gcongr)
      _ = _ := by
        dsimp [c]
        have wn : (W:ℝ)≠0 := by positivity
        have mn : (M:ℝ)≠0 := by positivity
        have bn : (B:ℝ)≠0 := by positivity
        field_simp [wn,mn,bn]
        ring
  have coll : (∑ ij∈P,R ij)≤32*n*(B:ℝ)^3*(n/W+2*(W:ℝ)/M)+J := by
    have q := sum_le_sum term
    rw [sum_add_distrib,← sum_filter] at q
    exact q.trans (add_le_add_right sumG J)
  have main := H_le_exact_list_ratios slots s r bounds U us rank fits
  change (H M A (window s M):ℝ) ≤
    2*n + ((((S\U).filter (fun i=>2≤(label i).primeFactors.card)).card:ℝ)+
       2*∑ ij∈P,R ij)*r at main
  rw [diff] at main
  refine ⟨U,ut,fits,?_⟩
  apply main.trans
  have rn : (r:ℝ)≤B := by exact_mod_cast min_le_left B (Nat.log 2 M)
  have rl : (r:ℝ)≤Nat.log 2 M := by exact_mod_cast min_le_right B (Nat.log 2 M)
  calc
    _ ≤ 2*n + (8*n*(B:ℝ)^2*L/M +
          2*(32*n*B^3*(n/W+2*(W:ℝ)/M)+J))*r := by
      exact add_le_add_left (mul_le_mul_of_nonneg_right
        (add_le_add loss (mul_le_mul_of_nonneg_left coll (by norm_num))) (Nat.cast_nonneg _)) _
    _ = 2*n + (8*n*(B:ℝ)^2*L/M +64*n*B^3*(n/W+2*(W:ℝ)/M))*r+2*J*r := by ring
    _ ≤ _ := by
      apply add_le_add
      · exact add_le_add_left (mul_le_mul_of_nonneg_left rn (by positivity)) _
      · exact mul_le_mul_of_nonneg_left rl (by positivity)


set_option maxHeartbeats 900000 in
/-- The lower-growth bound with the rounded cutoff and the actual
residual long-lcm mass. No restriction on the target shift is used. -/
theorem H_lower_growth_parameters (A : Finset ℕ) (s M : ℕ) (t : ℝ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (t2 : 2 ≤ t) (scale : (A.card : ℝ)*t^16 ≤ M) (scaleCube : t^24 ≤ M)
    (divisors : ∀ h : ℕ, 0 < h → h ≤ M → (h.divisors.card : ℝ) ≤ t) :
    ∃ slots : ExtractedSlots A M ⌈(M : ℝ)/t^8⌉₊,
      ∃ U ⊆ (A ×ˢ (univ : Finset Bool)).filter
        (fun i => 2≤(slotLabel slots i).primeFactors.card),
        (∀ h, (U.filter (fun i=>slotLabel slots i=h)).card≤(exactList s M h).card) ∧
        (H M A (window s M) : ℝ) ≤
          2*A.card + 336*(A.card : ℝ)/t^4 +
            2*longCollisionMass slots s U * (Nat.log 2 M : ℝ) := by
  let n : ℝ := A.card
  let w := (M : ℝ)/t^8
  let W := ⌈w⌉₊
  let B := ⌊t⌋₊
  have t1 : 1 ≤ t := by linarith
  have tp : 0 < t := by linarith
  have Mp : 0 < (M : ℝ) := (show 0 < t^24 by positivity).trans_le scaleCube
  have w1 : 1 ≤ w := (le_div_iff₀ (by positivity)).mpr
    (by simpa using (pow_le_pow_right₀ t1 (show 8 ≤ 24 by decide)).trans scaleCube)
  have wLo : w ≤ (W : ℝ) := Nat.le_ceil w
  have wHi : (W : ℝ) ≤ 2*w := by
    have e := Nat.ceil_lt_add_one ((zero_le_one : (0 : ℝ) ≤ 1).trans w1)
    linarith
  have Wp : 0 < (W : ℝ) := zero_lt_one.trans_le (w1.trans wLo)
  have Bp : 0 < B := Nat.le_floor (by norm_num; linarith)
  have BHi : (B : ℝ) ≤ t := Nat.floor_le tp.le
  have cube : (M : ℝ)^2 ≤ (W : ℝ)^3 := by
    refine le_trans ?_ (pow_le_pow_left₀ (show 0 ≤ w by positivity) wLo 3)
    dsimp [w]
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    convert mul_le_mul_of_nonneg_left scaleCube (show 0 ≤ (M : ℝ)^2 by positivity)
      using 1; ring
  have cof : (M : ℝ)*n ≤ (W : ℝ)*(W : ℝ) := by
    refine le_trans ?_ (mul_le_mul wLo wLo (show 0 ≤ w by positivity) Wp.le)
    dsimp [w]
    rw [div_mul_div_comm]
    apply (le_div_iff₀ (by positivity)).mpr
    convert mul_le_mul_of_nonneg_left scale Mp.le using 1; ring
  have space : 4*(W : ℝ)*(B : ℝ)^2 ≤ M := by
    calc
      _ ≤ 4*(2*w)*t^2 := by gcongr
      _ = (M : ℝ)*(8*t^2/t^8) := by dsimp [w]; ring
      _ ≤ _ := by
        apply mul_le_of_le_one_right Mp.le
        apply (div_le_iff₀ (by positivity)).mpr
        have big : (8 : ℝ) ≤ t^6 :=
          (by norm_num : (8 : ℝ) ≤ 2^6).trans (pow_le_pow_left₀ (by norm_num) t2 6)
        have h := mul_le_mul_of_nonneg_right big (show 0 ≤ t^2 by positivity)
        convert h using 1; ring
  have nw : n/(W : ℝ) ≤ 1/t^8 := by
    apply (div_le_div_iff₀ Wp (by positivity)).mpr
    rw [one_mul]
    refine le_trans ?_ wLo
    dsimp [w]
    apply (le_div_iff₀ (by positivity)).mpr
    convert scale using 1; ring
  have wm : (W : ℝ)/M ≤ 2/t^8 := by
    apply (div_le_iff₀ Mp).mpr
    convert wHi using 1; dsimp [w]; ring
  obtain ⟨slots⟩ := extracted_slots_exists A M W (by exact_mod_cast Wp) bounds
  obtain ⟨U,us,fits,finite⟩ := H_le_lower_growth_finite slots s W B bounds
    (by exact_mod_cast Mp) (by exact_mod_cast Wp) (by exact_mod_cast Wp) Bp
    (by exact_mod_cast cube) (by dsimp [n] at cof; exact_mod_cast cof) (by exact_mod_cast space)
    (fun h hp hm => Nat.le_floor (divisors h hp hm))
  refine ⟨slots,U,us,fits,finite.trans ?_⟩
  apply add_le_add_right
  change 2*n + (8*n*(B : ℝ)^2*W/M +
    64*n*B^3*(n/W + 2*W/M))*B ≤ 2*n + 336*n/t^4
  calc
    _ = 2*n + (8*n*(B : ℝ)^2*((W : ℝ)/M) +
        64*n*B^3*(n/W + 2*((W : ℝ)/M)))*B := by ring
    _ ≤ 2*n + (8*n*t^2*(2/t^8) +
        64*n*t^3*(1/t^8 + 2*(2/t^8)))*t := by gcongr
    _ = 2*n + (16*n/t^5 + 320*n/t^4) := by field_simp [tp.ne']; ring
    _ ≤ _ := by
      have h : 16*n/t^5 ≤ 16*n/t^4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ t1 (by decide))
      calc
        _ ≤ 2*n + (16*n/t^4 + 320*n/t^4) :=
          add_le_add_left (add_le_add_right h _) _
        _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- Section 7: in the lower-growth regime the short collisions and list
losses have a power saving, uniformly in the shift. The sole remaining
term is the actual ordered long-lcm mass times the logarithmic repair cost. -/
theorem H_lower_growth_asymptotic (ε : ℝ) (eps : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M s : ℕ),
      N ≤ A.card →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (A.card : ℝ)^(1+ε) ≤ M →
      ((H M A (window s M) : ℝ) ≤ 2*A.card) ∨
      ∃ W : ℕ, ∃ slots : ExtractedSlots A M W,
        ∃ U ⊆ (A ×ˢ (univ : Finset Bool)).filter
          (fun i => 2≤(slotLabel slots i).primeFactors.card),
          (∀ h, (U.filter (fun i=>slotLabel slots i=h)).card≤(exactList s M h).card) ∧
          (H M A (window s M) : ℝ) ≤
            2*A.card + 336*(A.card : ℝ)^(1-c) +
              2*longCollisionMass slots s U * (Nat.log 2 M : ℝ) := by
  let δ : ℝ := min ε 1 / 32
  have δpos : 0 < δ := div_pos (lt_min eps zero_lt_one) (by norm_num)
  have saving : 16*δ ≤ ε := by
    have e := min_le_left ε (1 : ℝ)
    dsimp [δ]
    linarith
  have deltaBound : 24*δ ≤ 1 := by
    have e := min_le_right ε (1 : ℝ)
    dsimp [δ]
    linarith
  let K : ℕ := 1
  let e := 4*K+1
  obtain ⟨k, hk⟩ := exists_nat_ge ((e : ℝ)/δ)
  have kbig : (e : ℝ) ≤ δ*k := by
    have h := (div_le_iff₀ δpos).mp hk
    simpa [mul_comm] using h
  have kpos : 0 < k := by
    by_contra hk0
    have kz : k = 0 := by omega
    have ep : 0 < e := by dsimp [e]; positivity
    simp [kz,ep.ne'] at kbig
  let C := (k^k)^(2^k)
  obtain ⟨Q,hQ⟩ := exists_nat_ge ((2 : ℝ)^δ⁻¹)
  let N := max 8 (max C Q)
  refine ⟨4*δ,by positivity,N,?_⟩
  intro A M s hN bounds large
  let n : ℝ := A.card
  have n8 : 8 ≤ A.card := (le_max_left 8 (max C Q)).trans hN
  have n8r : (8 : ℝ) ≤ n := by dsimp [n]; exact_mod_cast n8
  have n1 : 1 ≤ n := by linarith
  have np : 0 < n := by linarith
  by_cases cubic : (2*A.card-1)^3 ≤ M
  · have ne : A.Nonempty := card_pos.mp (by omega)
    have h := (H_le_two_sub_one_of_cube A M s ne bounds cubic).trans (Nat.sub_le _ _)
    have h' : (H M A (window s M) : ℝ) ≤ 2*A.card := by exact_mod_cast h
    exact Or.inl h'
  · have upper : M ≤ A.card^4 := by
      calc
        M ≤ (2*A.card-1)^3 := (lt_of_not_ge cubic).le
        _ ≤ (2*A.card)^3 := Nat.pow_le_pow_left (Nat.sub_le _ _) 3
        _ = 8*A.card^3 := by ring
        _ ≤ _ := by
          rw [show A.card^4 = A.card*A.card^3 by ring]
          exact Nat.mul_le_mul_right _ n8
    let t := n^δ
    have t2 : 2 ≤ t := by
      have qn : Q ≤ A.card := ((le_max_right C Q).trans (le_max_right 8 _)).trans hN
      have qr : (Q : ℝ) ≤ n := by dsimp [n]; exact_mod_cast qn
      have h := Real.rpow_le_rpow (by positivity : 0 ≤ (2 : ℝ)^δ⁻¹) (hQ.trans qr) δpos.le
      rwa [Real.rpow_inv_rpow (by norm_num : (0 : ℝ) ≤ 2) δpos.ne'] at h
    have scale : n*t^16 ≤ (M : ℝ) := by
      calc
        n*t^16 = n^(1+16*δ : ℝ) := by
          dsimp [t]
          rw [← Real.rpow_natCast (n^δ) 16, ← Real.rpow_mul np.le]
          nth_rw 1 [← Real.rpow_one n]
          rw [← Real.rpow_add np]
          congr 1
          ring
        _ ≤ n^(1+ε : ℝ) := Real.rpow_le_rpow_of_exponent_le n1 (by linarith)
        _ ≤ _ := large
    have scaleCube : t^24 ≤ (M : ℝ) := by
      dsimp [t]
      rw [← Real.rpow_natCast (n^δ) 24, ← Real.rpow_mul np.le]
      have exp : δ*(24 : ℝ) ≤ 1+ε := by linarith
      exact (Real.rpow_le_rpow_of_exponent_le n1 (by simpa using exp)).trans large
    have dBound (h : ℕ) (hp : 0 < h) (hm : h ≤ M^K) : (h.divisors.card : ℝ) ≤ t := by
      have cn : C ≤ A.card := ((le_max_left C Q).trans (le_max_right 8 _)).trans hN
      have p : h.divisors.card^k ≤ A.card^e := by
        calc
          _ ≤ C*h := divisor_count_power_bound h k hp kpos
          _ ≤ A.card * (A.card^4)^K := Nat.mul_le_mul cn (hm.trans (Nat.pow_le_pow_left upper K))
          _ = _ := by dsimp [e]; rw [← pow_mul,pow_succ]; ac_rfl
      have pr : (h.divisors.card : ℝ)^k ≤ n^e := by dsimp [n]; exact_mod_cast p
      have tp : n^e ≤ t^k := by
        dsimp [t]
        rw [← Real.rpow_natCast n e, ← Real.rpow_natCast (n^δ) k, ← Real.rpow_mul np.le]
        exact Real.rpow_le_rpow_of_exponent_le n1 kbig
      apply le_of_not_gt
      intro lt
      exact (not_lt_of_ge (pr.trans tp)) (pow_lt_pow_left₀ lt (by positivity) kpos.ne')
    obtain ⟨slots,U,us,fits,h⟩ := H_lower_growth_parameters A s M t bounds t2 scale scaleCube
      (fun h hp hm => dBound h hp (by simpa [K] using hm))
    refine Or.inr ⟨_,slots,U,us,fits,?_⟩
    have eq : n/t^4 = n^(1-4*δ : ℝ) := by
      dsimp [t]
      rw [← Real.rpow_natCast (n^δ) 4, ← Real.rpow_mul np.le, Real.rpow_sub np,
        Real.rpow_one, mul_comm 4 δ]
      norm_num
    have eq' : 336*n/t^4 = 336*n^(1-4*δ : ℝ) := by
      rw [mul_div_assoc,eq]
    exact h.trans (by rw [eq'])

end Erdos708
