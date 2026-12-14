import Erdos708.Deficit
import Erdos708.MultipleCounts

namespace Erdos708
open Finset

private theorem cancel_core (m d x : ℕ) (mp : 0 < m) :
    m ∣ d*x ↔ m / m.gcd d ∣ x := by
  let g := m.gcd d
  have gp : 0 < g := Nat.gcd_pos_of_pos_left d mp
  have gm : g*(m/g) = m := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have gd : g*(d/g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have cp : (m/g).Coprime (d/g) := Nat.coprime_div_gcd_div_gcd gp
  have e : m ∣ d*x ↔ (m/g) ∣ (d/g)*x := by
    rw [← Nat.mul_dvd_mul_iff_left (b := m/g) gp,← mul_assoc,gm,gd]
  exact e.trans ⟨cp.dvd_of_dvd_mul_left,fun h => h.trans (dvd_mul_left _ _)⟩

private theorem segment_cover (S : Finset ℕ) (s d t : ℕ) (u r : ℕ → ℕ)
    (dp : 0 < d) (shape : ∀ a ∈ S, a = d*u a*r a)
    (bij : Set.BijOn u S (window t S.card)) :
    ∃ F ⊆ window s (d*S.card), F.card = S.card ∧
      ∀ p : ℕ, p.Prime → ∀ j : ℕ, countLevel S (p^j) ≤ countLevel F (p^j) +
        (S.filter (fun a => p ∣ r a)).card + (if p ≤ t+S.card then 1 else 0) := by
  let W := window (s/d) S.card
  let F := W.image (fun x => d*x)
  have fc : F.card = S.card := by
    have inj : Function.Injective (fun x => d*x) := fun _ _ e => Nat.eq_of_mul_eq_mul_left dp e
    simp [F,card_image_of_injective _ inj,W,window]
  refine ⟨F,?_,fc,?_⟩
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hx
    apply mem_Ioc.mpr
    constructor
    · rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul dp).mp lo
    · refine (Nat.mul_le_mul_left d hi).trans ?_
      rw [mul_add,mul_comm d (s/d)]
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  intro p pp j
  let m := p^j
  let q := m / m.gcd d
  have mp : 0 < m := pow_pos pp.pos _
  have qp : 0 < q := Nat.div_pos (Nat.le_of_dvd mp (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left d mp)
  have target : countLevel W q ≤ countLevel F m := by
    apply card_le_card_of_injOn (fun x => d*x)
    · intro x hx
      obtain ⟨hw,hq⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_image_of_mem _ hw,(cancel_core m d x mp).mpr hq⟩
    · intro x _ y _ e
      exact Nat.eq_of_mul_eq_mul_left dp e
  have comp : countLevel (window t S.card) q ≤ countLevel W q +
      (if p ≤ t+S.card then 1 else 0) := by
    by_cases one : q = 1
    · simp [one,countLevel,W,window]
    by_cases h : p ≤ t+S.card
    · rw [if_pos h]
      exact (countLevel_window_error t S.card q qp).2.trans
        (Nat.add_le_add_right (countLevel_window_error (s/d) S.card q qp).1 _)
    have dv : q ∣ p^j := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m d)
    obtain ⟨k,_,e⟩ := (Nat.dvd_prime_pow pp).mp dv
    have kp : 0 < k := Nat.pos_of_ne_zero (fun z => one (by rw [e,z,pow_zero]))
    have pq : p ≤ q := Nat.le_of_dvd qp (by rw [e]; exact dvd_pow_self p kp.ne')
    have top : t+S.card < q := lt_of_not_ge h |>.trans_le pq
    rw [countLevel_window t _ _ qp,Nat.div_eq_of_lt top]
    simp
  let R := S.filter (fun a => p ∣ r a)
  let C := (S.filter (m ∣ ·)) \ R
  have src : C.card ≤ countLevel (window t S.card) q := by
    apply card_le_card_of_injOn u
    · intro a ha
      obtain ⟨hs,out⟩ := mem_sdiff.mp ha
      obtain ⟨sa,dv⟩ := mem_filter.mp hs
      have cp := pp.coprime_iff_not_dvd.mpr (show ¬p ∣ r a from fun h => out (mem_filter.mpr ⟨sa,h⟩))
      rw [shape a sa] at dv
      exact mem_filter.mpr ⟨bij.1 sa,(cancel_core m d _ mp).mp
        ((cp.pow_left j).dvd_of_dvd_mul_right dv)⟩
    · intro x hx y hy e
      exact bij.2.1 (mem_filter.mp (mem_sdiff.mp hx).1).1 (mem_filter.mp (mem_sdiff.mp hy).1).1 e
  have sub : S.filter (m ∣ ·) ⊆ C ∪ R := by
    intro a ha
    by_cases h : a ∈ R
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,h⟩)
  have hs := (card_le_card sub).trans (card_union_le C R)
  change (S.filter (m ∣ ·)).card ≤ countLevel F m + R.card + _
  omega

private theorem filtered_count_union {A B : Finset ℕ} (h : Disjoint A B)
    (p : ℕ → Prop) [DecidablePred p] :
    ((A ∪ B).filter p).card = (A.filter p).card + (B.filter p).card := by
  rw [filter_union,card_union_of_disjoint (h.mono (filter_subset _ _) (filter_subset _ _))]

set_option maxHeartbeats 1500000 in
private theorem segments_cover (J : Finset ℕ) (S : ℕ → Finset ℕ)
    (d t u r : ℕ → ℕ) (s M : ℕ)
    (dp : ∀ i ∈ J, 0 < d i)
    (shape : ∀ i ∈ J, ∀ a ∈ S i, a = d i*u a*r a)
    (bij : ∀ i ∈ J, Set.BijOn u (S i) (window (t i) (S i).card))
    (dis : (↑J : Set ℕ).PairwiseDisjoint S)
    (budget : ∑ i ∈ J, d i*(S i).card ≤ M) :
    ∃ F ⊆ window s M, F.card = (J.biUnion S).card ∧
      ∀ p : ℕ, p.Prime → ∀ j : ℕ, countLevel (J.biUnion S) (p^j) ≤ countLevel F (p^j) +
        ((J.biUnion S).filter (fun a => p ∣ r a)).card +
        ∑ i ∈ J, if p ≤ t i+(S i).card then 1 else 0 := by
  classical
  induction J using Finset.induction_on generalizing s M with
  | empty => exact ⟨∅,empty_subset _,by simp,by simp [countLevel]⟩
  | @insert i J hi ih =>
    let L := d i*(S i).card
    rw [sum_insert hi] at budget
    have hL : L ≤ M := by dsimp [L]; omega
    have inc := subset_insert i J
    have dj : (↑J : Set ℕ).PairwiseDisjoint S := fun _ ha _ hb ne => dis (inc ha) (inc hb) ne
    have sep : Disjoint (S i) (J.biUnion S) := by
      apply disjoint_left.mpr
      intro a ha hb
      obtain ⟨j,hj,h⟩ := mem_biUnion.mp hb
      exact disjoint_left.mp (dis (mem_insert_self i J) (inc hj)
        (fun eq => hi (eq.symm ▸ hj))) ha h
    obtain ⟨E,es,ec,eh⟩ := segment_cover (S i) s (d i) (t i) u r
      (dp i (mem_insert_self ..)) (shape i (mem_insert_self ..)) (bij i (mem_insert_self ..))
    obtain ⟨F,fs,fc,fh⟩ := ih (s+L) (M-L) (fun j hj => dp j (inc hj))
      (fun j hj => shape j (inc hj)) (fun j hj => bij j (inc hj)) dj (by dsimp [L]; omega)
    have ef : Disjoint E F := by
      apply disjoint_left.mpr
      intro b he hf
      have h : b ≤ s+L := (mem_Ioc.mp (es he)).2
      exact (not_lt_of_ge h) (mem_Ioc.mp (fs hf)).1
    rw [biUnion_insert]
    refine ⟨E ∪ F,?_,?_,?_⟩
    · intro b hb
      apply mem_Ioc.mpr
      rcases mem_union.mp hb with he|hf
      · have h : s < b ∧ b ≤ s+L := mem_Ioc.mp (es he)
        omega
      · have h := mem_Ioc.mp (fs hf)
        omega
    · rw [card_union_of_disjoint ef,card_union_of_disjoint sep,ec,fc]
    · intro p hp j
      have a := eh p hp j
      have b := fh p hp j
      unfold countLevel at a b ⊢
      rw [filtered_count_union sep,filtered_count_union ef,filtered_count_union sep,sum_insert hi]
      omega

set_option maxHeartbeats 1500000 in
/-- Interval transport, Theorem 3. Index each interval occurrence separately.
Repeated group divisors and overlapping quotient intervals are allowed. -/
theorem tau_le_progression_cover (A J : Finset ℕ) (S : ℕ → Finset ℕ)
    (d t u r : ℕ → ℕ) (s M : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (partition : J.biUnion S = A) (dis : (↑J : Set ℕ).PairwiseDisjoint S)
    (dp : ∀ i ∈ J, 0 < d i)
    (shape : ∀ i ∈ J, ∀ a ∈ S i, a = d i*u a*r a)
    (bij : ∀ i ∈ J, Set.BijOn u (S i) (window (t i) (S i).card))
    (budget : ∑ i ∈ J, d i*(S i).card ≤ M) :
    tau A (window s M) ≤ A.card + (∑ a ∈ A, (r a).primeFactors.card) +
      ∑ i ∈ J, (primesTo (t i+(S i).card)).card := by
  classical
  obtain ⟨F,sub,fc,h⟩ := segments_cover J S d t u r s M dp shape bij dis budget
  rw [partition] at fc h
  refine (tau_le_deficit_cost M s bounds sub).trans ?_
  rw [fc,add_assoc]
  apply Nat.add_le_add_left
  let P := primesTo M
  let H := fun i => t i+(S i).card
  have step (p : ℕ) (hp : p ∈ P) :
      (exponentsTo M p).sup (fun j => countLevel A (p^j) - countLevel F (p^j)) ≤
      (A.filter (fun a => p ∣ r a)).card + ∑ i ∈ J, if p ≤ H i then 1 else 0 := by
    apply Finset.sup_le
    intro j _
    have q := h p (mem_filter.mp hp).2 j
    rw [add_assoc] at q
    exact Nat.sub_le_iff_le_add'.mpr q
  refine (sum_le_sum step).trans ?_
  rw [sum_add_distrib]
  apply Nat.add_le_add
  · have rp (a : ℕ) (ha : a ∈ A) : r a ≠ 0 := by
      obtain ⟨i,hi,hs⟩ := mem_biUnion.mp (show a ∈ J.biUnion S by rwa [partition])
      intro z
      have eq := shape i hi a hs
      rw [z,mul_zero] at eq
      exact (bounds a ha).1.ne' eq
    calc
      _ = ∑ p ∈ P, ∑ a ∈ A, if p ∣ r a then 1 else 0 := by simp
      _ ≤ _ := by
        rw [sum_comm]
        apply sum_le_sum
        intro a ha
        rw [← sum_filter]
        simp only [sum_const,smul_eq_mul,mul_one]
        apply card_le_card
        intro p hp
        obtain ⟨pm,dv⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp pm).2,dv,rp a ha⟩
  · rw [sum_comm]
    apply sum_le_sum
    intro i _
    rw [← sum_filter]
    simp only [sum_const,smul_eq_mul,mul_one]
    apply card_le_card
    intro p hp
    obtain ⟨pm,le⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),(mem_filter.mp pm).2⟩

end Erdos708
