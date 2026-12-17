import Erdos708.LargeM
import Mathlib.Tactic.Ring

namespace Erdos708
open Finset

def additionalFrequency {A : Finset ℕ} {M W : ℕ} (slots : ExtractedSlots A M W)
    (U : Finset Slot) (h : ℕ) :=
  (U.filter (fun i => additionalSlot slots i ∧ slotLabel slots i = h)).card

/-- At each numerical cofactor, charge at most one slot to each extracted
group. The group's heaviness pays the product of cofactor and frequency. -/
theorem additional_frequency_budget {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (h : ℕ) :
    W * (h * additionalFrequency slots U h) ≤ M*A.card := by
  let V := U.filter (fun i => additionalSlot slots i ∧ slotLabel slots i = h)
  let d := fun i : Slot => (slots.main i.1).getD 0
  let D := V.image d
  let B := fun z => A.filter (fun a => slots.main a = some z)
  have detail (i : Slot) (hi : i ∈ V) :
      i.1 ∈ A ∧ i.2 = false ∧ slots.main i.1 = some (d i) ∧ h*d i = i.1 := by
    obtain ⟨mem,⟨flag,none⟩,eq⟩ := mem_filter.mp hi
    have row := (mem_product.mp (sub mem)).1
    have someD : slots.main i.1 = some (d i) := by
      cases hm : slots.main i.1 <;> simp_all [d]
    have left := (slots.extracted i.1 row _ someD).1
    have right := (slots.extracted i.1 row _ someD).2.1
    have div : d i ∣ i.1 := by
      rw [← left]
      exact ⟨slots.right i.1,(slots.product i.1 row).symm⟩
    exact ⟨row,flag,someD,by
      have e : i.1/d i = h := by simpa [slotLabel, flag,right] using eq
      rw [← e,Nat.div_mul_cancel div]⟩
  have inj : Set.InjOn d (↑V : Set Slot) := by
    intro i hi j hj eq
    obtain ⟨_,iflag,_,ix⟩ := detail i hi
    obtain ⟨_,jflag,_,jx⟩ := detail j hj
    exact Prod.ext (ix.symm.trans ((congrArg (h*·) eq).trans jx)) (iflag.trans jflag.symm)
  have localBudget (z : ℕ) (hz : z ∈ D) : W*h ≤ M*(B z).card := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    obtain ⟨row,_,hm,eq⟩ := detail i hi
    have heavy := slots.group_heavy (d i) ⟨i.1,mem_filter.mpr ⟨row,hm⟩⟩
    calc
      _ ≤ (d i*(B (d i)).card)*h := Nat.mul_le_mul_right h heavy
      _ = (h*d i)*(B (d i)).card := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (eq ▸ (bounds i.1 row).2)
  have count : (∑ z ∈ D, (B z).card) ≤ A.card := by
    have e (z : ℕ) : (B z).card = ∑ _ ∈ B z, (1 : ℕ) := by simp
    simp_rw [e]
    have h := sum_fiberwise_eq_sum_filter A (D.image some) slots.main (fun _ => (1 : ℕ))
    rw [sum_image (fun _ _ _ _ eq => Option.some.inj eq)] at h
    change (∑ z ∈ D, ∑ _ ∈ B z, 1) = _ at h
    rw [h]
    simpa using card_filter_le A (fun a => slots.main a ∈ D.image some)
  change W*(h*V.card) ≤ _
  rw [← card_image_of_injOn inj]
  change W*(h*D.card) ≤ _
  calc
    _ = ∑ _ ∈ D, W*h := by simp [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
    _ ≤ ∑ z ∈ D, M*(B z).card := sum_le_sum localBudget
    _ = M*(∑ z ∈ D, (B z).card) := (mul_sum ..).symm
    _ ≤ _ := Nat.mul_le_mul_left _ count

/-- Bound the load summed over the divisors of a positive certificate value.
The denominators may be lengths of restricted assignment lists. -/
theorem additional_divisor_load {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (b : ℕ) (size : ℕ → ℕ) (c : ℝ) (mp : 0 < M) (wp : 0 < W) (cp : 0 < c)
    (lists : ∀ h, 0 < additionalFrequency slots U h → 0 < h →
      c*((M : ℝ)/h) ≤ size h) :
    (∑ h ∈ b.divisors, (additionalFrequency slots U h : ℝ)/size h) ≤
      (b.divisors.card : ℝ) * ((A.card : ℝ)/(c*W)) := by
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro h hd
  let μ := additionalFrequency slots U h
  have hr : (0 : ℝ) < h := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have mr : (0 : ℝ) < M := by exact_mod_cast mp
  have wr : (0 : ℝ) < W := by exact_mod_cast wp
  by_cases zero : μ = 0
  · simp [μ,zero]
    exact div_nonneg (by positivity) (by positivity)
  have lower := lists h (Nat.pos_of_ne_zero zero) (Nat.pos_of_mem_divisors hd)
  have budget := additional_frequency_budget slots U sub bounds h
  have castBudget : (W : ℝ)*((h : ℝ)*μ) ≤ M*(A.card : ℝ) := by
    exact_mod_cast budget
  calc
    _ ≤ (μ : ℝ)/(c*((M : ℝ)/h)) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) lower
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [show (μ : ℝ)*(c*(W : ℝ)) = (c/(h : ℝ))*((W : ℝ)*((h : ℝ)*μ)) by
        field_simp [hr.ne']; ring,
        show (A.card : ℝ)*(c*((M : ℝ)/h)) = (c/(h : ℝ))*(M*(A.card : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left castBudget (by positivity)

/-- Expected extra-label load at a fixed positive target. The target's
divisor count, rather than a bound on pairwise lcms, pays this part. -/
theorem additional_point_load {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (s b : ℕ) (c : ℝ) (mp : 0 < M) (wp : 0 < W) (cp : 0 < c)
    (lists : ∀ h, 0 < additionalFrequency slots U h → 0 < h →
      c*((M : ℝ)/h) ≤ (exactList s M h).card) :
    (∑ h ∈ b.divisors, (additionalFrequency slots U h : ℝ)/(exactList s M h).card) ≤
      (b.divisors.card : ℝ) * ((A.card : ℝ)/(c*W)) := by
  exact additional_divisor_load slots U sub bounds b (fun h => (exactList s M h).card)
    c mp wp cp lists

/-- For compatible blocks a common prime contributes its whole atom
to the gcd. The square bounds then force the lcm below M. -/
theorem atom_bounded_lcm_le {M h k : ℕ} (hp : 0 < h) (kp : 0 < k)
    (hb : AtomSquareBound M h) (kb : AtomSquareBound M k)
    (comp : compatibleLabels h k) (overlap : 1 < h.gcd k) : h.lcm k ≤ M := by
  let p := (h.gcd k).minFac
  have prime : p.Prime := Nat.minFac_prime (by omega)
  have pd := Nat.minFac_dvd (h.gcd k)
  have ph := Nat.mem_primeFactors.mpr ⟨prime,pd.trans (Nat.gcd_dvd_left h k),hp.ne'⟩
  have pk := Nat.mem_primeFactors.mpr ⟨prime,pd.trans (Nat.gcd_dvd_right h k),kp.ne'⟩
  let q := p^h.factorization p
  have qp : 0 < q := pow_pos prime.pos _
  have equal := comp p ph pk
  have qh : q ∣ h := (prime.pow_dvd_iff_le_factorization hp.ne').mpr le_rfl
  have qk : q ∣ k := (prime.pow_dvd_iff_le_factorization kp.ne').mpr equal.le
  have lower := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left k hp) (Nat.dvd_gcd qh qk)
  have hsq : h^2 ≤ M*q := hb p ph
  have ksq : k^2 ≤ M*q := by simpa [q,equal] using kb p pk
  have pair : h*k ≤ M*q := by
    rcases le_total h k with le | le
    · exact (Nat.mul_le_mul_right k le).trans (by simpa [pow_two] using ksq)
    · exact (Nat.mul_le_mul_left h le).trans (by simpa [pow_two] using hsq)
  have le := (Nat.mul_le_mul_right (h.lcm k) lower).trans ((Nat.gcd_mul_lcm h k).le.trans pair)
  exact Nat.le_of_mul_le_mul_left (by simpa [Nat.mul_comm] using le) qp

/-- For a short lcm the rounding error in the collision bound costs at
most a second copy of the gcd term. -/
theorem supportedList_collision_short (s M h k : ℕ) (c : ℝ)
    (X Y : Finset ℕ) (subX : X ⊆ exactList s M h) (subY : Y ⊆ exactList s M k)
    (mp : 0 < M) (hp : 0 < h) (kp : 0 < k) (cp : 0 < c)
    (short : h.lcm k ≤ M)
    (hs : c*((M : ℝ)/h) ≤ (X).card)
    (ks : c*((M : ℝ)/k) ≤ (Y).card) :
    (((X ∩ Y).card : ℝ) /
      ((X).card * (Y).card)) ≤
      (2*((h.gcd k : ℕ) : ℝ)/M) / c^2 := by
  have eq : ((h.gcd k : ℕ) : ℝ) * (h.lcm k : ℝ) = (h : ℝ)*k := by
    exact_mod_cast Nat.gcd_mul_lcm h k
  have mp' : (0 : ℝ) < M := by exact_mod_cast mp
  have lp : (h.lcm k : ℝ) ≤ M := by exact_mod_cast short
  have term : (h : ℝ)*k/(M : ℝ)^2 ≤ ((h.gcd k : ℕ) : ℝ)/M := by
    apply (div_le_div_iff₀ (by positivity) mp').mpr
    rw [← eq, pow_two]
    have h := mul_le_mul_of_nonneg_left lp
      (show 0 ≤ (((h.gcd k : ℕ) : ℝ)*(M : ℝ)) by positivity)
    convert h using 1 <;> ring
  refine (supportedList_collision_bound s M h k c X Y subX subY mp hp kp cp hs ks).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have bound := add_le_add_left term (((h.gcd k : ℕ) : ℝ)/M)
  convert bound using 1; ring

/-- Short-lcm bound for the full exact lists. -/
theorem exactList_collision_short (s M h k : ℕ) (c : ℝ)
    (mp : 0 < M) (hp : 0 < h) (kp : 0 < k) (cp : 0 < c)
    (short : h.lcm k ≤ M)
    (hs : c*((M : ℝ)/h) ≤ (exactList s M h).card)
    (ks : c*((M : ℝ)/k) ≤ (exactList s M k).card) :
    (((exactList s M h ∩ exactList s M k).card : ℝ) /
      ((exactList s M h).card * (exactList s M k).card)) ≤
      (2*((h.gcd k : ℕ) : ℝ)/M) / c^2 :=
  supportedList_collision_short s M h k c _ _ Subset.rfl Subset.rfl mp hp kp cp short hs ks

/-- A pointwise bound on a sum by numerical type gives the same
bound on the sum of coincidence ratios averaged over the first list. -/
theorem sum_additional_supported_ratios {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (U : Finset Slot)
    (X : Finset ℕ) (Y : ℕ → Finset ℕ) (types : ℕ → Finset ℕ) (K : ℝ)
    (nonneg : 0 ≤ K)
    (support : ∀ b ∈ X, ∀ h, b ∈ Y h → 0 < additionalFrequency slots U h → h ∈ types b)
    (point : ∀ b ∈ X, (∑ h ∈ types b, (additionalFrequency slots U h : ℝ)/(Y h).card) ≤ K) :
    (∑ j ∈ U.filter (additionalSlot slots),
      (((X ∩ Y (slotLabel slots j)).card : ℝ) /
       ((X.card : ℝ) * (Y (slotLabel slots j)).card))) ≤ K := by
  classical
  let V := U.filter (additionalSlot slots)
  let w := fun h => ((Y h).card : ℝ)⁻¹
  let L := slotLabel slots
  change (∑ j ∈ V, ((X ∩ Y (L j)).card : ℝ)/((X.card : ℝ)*(Y (L j)).card)) ≤ K
  by_cases emp : X = ∅
  · simpa [emp] using nonneg
  have pos : (0 : ℝ) < X.card := by
    exact_mod_cast card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr emp)
  have byPoint (b : ℕ) (hb : b ∈ X) :
      (∑ j ∈ V, if b ∈ Y (L j) then w (L j) else 0) ≤ K := by
    have inc : V.filter (fun j => b ∈ Y (L j)) ⊆ V.filter (fun j => L j ∈ types b) := by
      intro i hi
      obtain ⟨mem,exactMem⟩ := mem_filter.mp hi
      obtain ⟨memU,add⟩ := mem_filter.mp mem
      refine mem_filter.mpr ⟨mem,support b hb (L i) exactMem ?_⟩
      exact card_pos.mpr ⟨i,mem_filter.mpr ⟨memU,add,rfl⟩⟩
    rw [← sum_filter]
    refine (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by dsimp [w]; positivity)).trans ?_
    rw [← sum_fiberwise_eq_sum_filter V (types b) L]
    have eq (h : ℕ) :
        (∑ j ∈ V.filter (fun j => L j = h), w (L j)) =
          (additionalFrequency slots U h : ℝ)/(Y h).card := by
      rw [show (∑ j ∈ V.filter (fun j => L j = h), w (L j)) =
          ∑ _ ∈ V.filter (fun j => L j = h), w h from sum_congr rfl fun j hj =>
            congrArg w (mem_filter.mp hj).2]
      simp only [sum_const,nsmul_eq_mul,div_eq_mul_inv,w]
      have same : V.filter (fun j => L j = h) =
          U.filter (fun j => additionalSlot slots j ∧ slotLabel slots j = h) := by
        ext i
        simp [V,L,and_assoc]
      rw [same]
      rfl
    simp_rw [eq]
    exact point b hb
  have each (j : Slot) :
      ((X ∩ Y (L j)).card : ℝ)/((X.card : ℝ)*(Y (L j)).card) =
        (∑ b ∈ X, if b ∈ Y (L j) then w (L j) else 0) /X.card := by
    rw [← sum_filter, filter_mem_eq_inter, sum_const,nsmul_eq_mul]
    simp [w,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]
  simp_rw [each,div_eq_mul_inv]
  rw [← sum_mul, sum_comm]
  apply (mul_le_mul_of_nonneg_right (sum_le_sum byPoint) (by positivity)).trans
  simp only [sum_const, nsmul_eq_mul]
  calc
    _ = K * ((X.card : ℝ) * (X.card : ℝ)⁻¹) := by ac_rfl
    _ ≤ K := by simp [pos.ne']

/-- Summing the arithmetic ratios over the additional slots amounts to
averaging their pointwise load over the exact list of the first label. -/
theorem sum_additional_collision_ratios {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (s z D : ℕ) (c : ℝ) (mp : 0 < M) (wp : 0 < W) (cp : 0 < c)
    (lists : ∀ h, 0 < additionalFrequency slots U h → 0 < h →
      c*((M : ℝ)/h) ≤ (exactList s M h).card)
    (target : ∀ b ∈ exactList s M z, b.divisors.card ≤ D) :
    (∑ j ∈ U.filter (additionalSlot slots),
      (((exactList s M z ∩ exactList s M (slotLabel slots j)).card : ℝ) /
       ((exactList s M z).card * (exactList s M (slotLabel slots j)).card))) ≤
      (D : ℝ)*((A.card : ℝ)/(c*W)) := by
  refine sum_additional_supported_ratios slots U (exactList s M z) (exactList s M)
    Nat.divisors _ (by positivity) ?_ ?_
  · intro b hb h bh _
    have bpos := (Nat.zero_le s).trans_lt (mem_Ioc.mp (mem_filter.mp hb).1).1
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp bh).2.1,bpos.ne'⟩
  · intro b hb
    exact (additional_point_load slots U sub bounds s b c mp wp cp lists).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast target b hb) (by positivity))

/-- The expected ordered collision count in the bounded-shift proof.
Use the short lcm bound on main/final pairs and the divisor bound on
target entries whenever an additional label occurs. -/
theorem supported_shift_collision_budget {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (s B : ℕ) (E : ℝ) (c : ℝ) (mp : 0 < M) (wp : 0 < W) (cp : 0 < c)
    (mixed : ∀ i ∈ U, 2 ≤ (slotLabel slots i).primeFactors.card)
    (divisors : ∀ i ∈ U, (slotLabel slots i).divisors.card ≤ B)
    (Y : ℕ → Finset ℕ) (valid : ∀ h, Y h ⊆ exactList s M h)
    (lists : ∀ i ∈ U, c*((M : ℝ)/slotLabel slots i) ≤ (Y (slotLabel slots i)).card)
    (extra : ∀ i ∈ U, (∑ j ∈ U.filter (additionalSlot slots),
      (((Y (slotLabel slots i) ∩ Y (slotLabel slots j)).card : ℝ) /
       ((Y (slotLabel slots i)).card * (Y (slotLabel slots j)).card))) ≤ E) :
    let label := slotLabel slots
    (∑ ij ∈ compatiblePairs U label,
      (((Y (label ij.1) ∩ Y (label ij.2)).card : ℝ) /
       ((Y (label ij.1)).card * (Y (label ij.2)).card))) ≤
      (2*((2*(U.card : ℝ)*B*((M : ℝ)*A.card+2*(W : ℝ)^2))/W)/M)/c^2 +
      2*(U.card : ℝ)*E := by
  classical
  dsimp only
  let L := slotLabel slots
  let X := fun i => Y (L i)
  let r := fun i j => (((X i ∩ X j).card : ℝ)/((X i).card*(X j).card))
  let a := fun i j => if additionalSlot slots j then r i j else 0
  let g := fun i j => (2*((L i).gcd (L j) : ℝ)/M)/c^2
  have row i (hi : i ∈ U) := (mem_product.mp (sub hi)).1
  have pos i (hi : i ∈ U) : 0 < L i :=
    Nat.pos_of_dvd_of_pos (slotLabel_unitary slots i (row i hi) (bounds i.1 (row i hi)).1).1
      (bounds i.1 (row i hi)).1
  have symmetric i j : r j i = r i j := by simp [r, inter_comm, mul_comm]
  have estimate (i j : Slot) (hi : i ∈ U) (hj : j ∈ U) :
      (if relevantLabels (L i) (L j) then r i j else 0) ≤
        (if relevantLabels (L i) (L j) then g i j else 0) + (a i j+a j i) := by
    by_cases rel : relevantLabels (L i) (L j)
    · rw [if_pos rel, if_pos rel]
      have nonneg : 0 ≤ g i j := by dsimp [g]; positivity
      by_cases aj : additionalSlot slots j
      · have al : 0 ≤ a j i := by dsimp [a]; split <;> positivity
        simp only [a,if_pos aj]
        linarith
      by_cases ai : additionalSlot slots i
      · simp only [a,if_neg aj,if_pos ai,symmetric]
        linarith
      have atoms (k : Slot) (hk : k ∈ U) (na : ¬additionalSlot slots k) :=
        slots.eligible_atoms (L k) (main_slot_eligible slots k (row k hk) na (mixed k hk)).1
      have short := atom_bounded_lcm_le (pos i hi) (pos j hj)
        (atoms i hi ai) (atoms j hj aj) rel.2.2 rel.2.1
      simpa only [a,if_neg aj,if_neg ai,add_zero] using
        (supportedList_collision_short s M (L i) (L j) c (X i) (X j) (valid _) (valid _)
          mp (pos i hi) (pos j hj) cp short
          (lists i hi) (lists j hj))
    · rw [if_neg rel, if_neg rel]
      have nonneg (k l : Slot) : 0 ≤ a k l := by dsimp [a,r]; split <;> positivity
      exact add_nonneg (by positivity) (add_nonneg (nonneg i j) (nonneg j i))
  have gcdBudget : (∑ ij ∈ compatiblePairs U L, g ij.1 ij.2) ≤
      (2*((2*(U.card : ℝ)*B*((M : ℝ)*A.card+2*(W : ℝ)^2))/W)/M)/c^2 := by
    have wn : (0 : ℝ) < W := by exact_mod_cast wp
    have bound := ordered_gcd_budget slots bounds U sub B mixed divisors
    have gcdBound : (∑ ij ∈ compatiblePairs U L, ((L ij.1).gcd (L ij.2) : ℝ)) ≤
        2*(U.card : ℝ)*B*((M : ℝ)*A.card+2*(W : ℝ)^2)/W := by
      apply (le_div_iff₀ wn).mpr
      rw [mul_comm _ (W : ℝ)]
      exact_mod_cast bound
    simp only [g, div_eq_mul_inv, ← sum_mul, ← mul_sum]
    have e := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left gcdBound (by norm_num : (0 : ℝ) ≤ 2))
        (Nat.cast_nonneg M)) (sq_nonneg c)
    simpa only [div_eq_mul_inv] using e
  have byRow (i : Slot) (hi : i ∈ U) :
      (∑ j ∈ U, a i j) ≤ E := by
    simp only [a, ← sum_filter]
    exact extra i hi
  have pairBound := sum_le_sum (fun i (hi : i ∈ U) =>
    sum_le_sum (fun j (hj : j ∈ U) => estimate i j hi hj))
  simp only [sum_add_distrib] at pairBound
  have swap : (∑ i ∈ U, ∑ j ∈ U, a j i) = (∑ i ∈ U, ∑ j ∈ U, a i j) := sum_comm
  rw [swap, ← two_mul] at pairBound
  have total := sum_le_sum byRow
  have enrich := add_le_add gcdBudget (mul_le_mul_of_nonneg_left total (by norm_num : (0 : ℝ) ≤ 2))
  simp only [sum_const,nsmul_eq_mul] at enrich
  simp only [compatiblePairs,sum_filter,sum_product] at enrich ⊢
  exact pairBound.trans (by simpa only [mul_assoc] using enrich)

/-- The expected collision budget for the full exact lists in a
window where the target divisor counts are bounded. -/
theorem bounded_shift_collision_budget {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (U : Finset Slot) (sub : U ⊆ A ×ˢ (univ : Finset Bool))
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (s B D : ℕ) (c : ℝ) (mp : 0 < M) (wp : 0 < W) (cp : 0 < c)
    (mixed : ∀ i ∈ U, 2 ≤ (slotLabel slots i).primeFactors.card)
    (divisors : ∀ i ∈ U, (slotLabel slots i).divisors.card ≤ B)
    (lists : ∀ i ∈ U, c*((M : ℝ)/slotLabel slots i) ≤ (exactList s M (slotLabel slots i)).card)
    (target : ∀ b ∈ window s M, b.divisors.card ≤ D) :
    let label := slotLabel slots
    (∑ ij ∈ compatiblePairs U label,
      (((exactList s M (label ij.1) ∩ exactList s M (label ij.2)).card : ℝ) /
       ((exactList s M (label ij.1)).card * (exactList s M (label ij.2)).card))) ≤
      (2*((2*(U.card : ℝ)*B*((M : ℝ)*A.card+2*(W : ℝ)^2))/W)/M)/c^2 +
      2*(U.card : ℝ)*((D : ℝ)*((A.card : ℝ)/(c*W))) := by
  refine supported_shift_collision_budget slots U sub bounds s B _ c mp wp cp mixed divisors
    (exactList s M) (fun _ => Subset.rfl) lists ?_
  intro i hi
  refine sum_additional_collision_ratios slots U sub bounds s (slotLabel slots i) D c mp wp cp ?_ ?_
  · intro h freq _
    obtain ⟨j,hj⟩ := card_pos.mp freq
    obtain ⟨mem,_,eq⟩ := mem_filter.mp hj
    simpa [eq] using lists j mem
  · exact fun b hb => target b (mem_filter.mp hb).1
set_option maxHeartbeats 600000 in
/-- Finite covering bound in the polynomial-shift argument, before
choosing the cutoffs. The divisor cap D is only for the target window. -/
theorem H_le_bounded_shift_finite (A : Finset ℕ) (s M W L B D : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (mp : 0 < M) (wp : 0 < W) (lp : 0 < L) (bp : 0 < B)
    (cube : M^2 ≤ L^3) (cofactor : M*A.card ≤ L*W)
    (space : 4*L*B^2 ≤ M)
    (divisors : ∀ h : ℕ, 0 < h → h ≤ M → h.divisors.card ≤ B)
    (target : ∀ b ∈ window s M, b.divisors.card ≤ D) :
    let n : ℝ := A.card
    (H M A (window s M) : ℝ) ≤
      2*n + (8*n*(B : ℝ)^2*L/M +
        2*(32*n*B^3*(n/W + 2*W/M) + 8*n*(n/W)*B*D))*B := by
  classical
  dsimp only
  obtain ⟨slots⟩ := extracted_slots_exists A M W wp bounds
  let S := A ×ˢ (univ : Finset Bool)
  let label := slotLabel slots
  let T := S.filter (fun i => 2 ≤ (label i).primeFactors.card)
  obtain ⟨U,ut,fits,ratioLower,loss⟩ := mixed_slots_ready slots s L B bounds mp wp lp bp
    cube cofactor space divisors
  have us : U ⊆ S := ut.trans (filter_subset _ _)
  have diff : (S \ U).filter (fun i => 2 ≤ (label i).primeFactors.card) = T \ U := by
    ext i
    simp [T,and_left_comm,and_comm]
  have db (i : Slot) (hi : i ∈ S) : (label i).divisors.card ≤ B := by
    have row := (mem_product.mp hi).1
    have ap := (bounds i.1 row).1
    have d := (slotLabel_unitary slots i row ap).1
    exact divisors _ (Nat.pos_of_dvd_of_pos d ap) ((Nat.le_of_dvd ap d).trans (bounds i.1 row).2)
  have rank (i : Slot) (hi : i ∈ S) : (label i).primeFactors.card ≤ B := by
    have row := (mem_product.mp hi).1
    have ap := (bounds i.1 row).1
    have pos := Nat.pos_of_dvd_of_pos (slotLabel_unitary slots i row ap).1 ap
    have le := (pow_prime_support_le_divisor_count (label i) pos).trans (db i hi)
    have lt : (label i).primeFactors.card < 2 ^ (label i).primeFactors.card := Nat.lt_two_pow_self
    omega
  let c : ℝ := 1/(2*(B : ℝ))
  have cp : 0 < c := by dsimp [c]; positivity
  let n : ℝ := A.card
  have un : (U.card : ℝ) ≤ 2*n := by
    dsimp [n]
    have h : U.card ≤ 2*A.card := (card_le_card us).trans_eq (by simp [S,Nat.mul_comm])
    exact_mod_cast h
  have coll := bounded_shift_collision_budget slots U us bounds s B D c mp wp cp
    (fun i hi => (mem_filter.mp (ut hi)).2) (fun i hi => db i (us hi))
    (fun i hi => by simpa [c,div_eq_mul_inv,mul_comm] using ratioLower i hi) target
  have main := H_le_exact_list_ratios slots s B bounds U us rank fits
  let r := fun ij : Slot × Slot => (((exactList s M (label ij.1) ∩ exactList s M (label ij.2)).card : ℝ)
    / ((exactList s M (label ij.1)).card*(exactList s M (label ij.2)).card))
  change (H M A (window s M) : ℝ) ≤
    2*n + ((((S \ U).filter (fun i => 2 ≤ (label i).primeFactors.card)).card : ℝ) +
      2 * ∑ ij ∈ compatiblePairs U label, r ij)*B at main
  rw [diff] at main
  have sumRatio : (∑ ij ∈ compatiblePairs U label, r ij) ≤
      32*n*(B : ℝ)^3*(n/W + 2*W/M) + 8*n*(n/W)*B*D := by
    refine coll.trans ?_
    dsimp only
    calc
      _ ≤ (2*((2*(2*n)*B*((M : ℝ)*n+2*(W : ℝ)^2))/W)/M)/c^2 +
          2*(2*n)*((D : ℝ)*(n/(c*W))) := by gcongr
      _ = _ := by
        dsimp [c]
        have wn : (W : ℝ) ≠ 0 := by positivity
        have mn : (M : ℝ) ≠ 0 := by positivity
        have bn : (B : ℝ) ≠ 0 := by positivity
        field_simp [wn,mn,bn]
        ring
  exact main.trans (add_le_add_left (mul_le_mul_of_nonneg_right
    (add_le_add loss (mul_le_mul_of_nonneg_left sumRatio (by norm_num))) (Nat.cast_nonneg _)) _)

end Erdos708
