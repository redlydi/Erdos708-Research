import Erdos708.GroupedHall
import Erdos708.AnchorFamilies
import Erdos708.Deficit

namespace Erdos708
open Finset

variable {ι β : Type*} [DecidableEq ι] [DecidableEq β]

private theorem disjoint_bank_card (P : Finset ι) (V : ι → Finset β)
    (dis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (V i) (V j)) :
    (P.biUnion V).card = ∑ i ∈ P, (V i).card := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert i P hi ih =>
    have d : Disjoint (V i) (P.biUnion V) := by
      apply disjoint_left.mpr
      intro b hb h
      obtain ⟨j,hj,hv⟩ := mem_biUnion.mp h
      exact disjoint_left.mp (dis i (mem_insert_self ..) j (mem_insert_of_mem hj)
        (fun eq => hi (eq ▸ hj))) hb hv
    rw [biUnion_insert,card_union_of_disjoint d,sum_insert hi,
      ih (fun i hi j hj ne => dis i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) ne)]

theorem semiprime_hall_small_mass (L x D N : ℝ)
    (lp : 0 < L) (xp : 0 < x) (xu : x ≤ 1) (nn : 0 ≤ N)
    (first : L*x/2 ≤ D) (second : D^2 ≤ N*(D+2*L*x^2)) :
    D/5 ≤ N := by
  have dp : 0 < D := lt_of_lt_of_le (by positivity : 0 < L*x/2) first
  have a : 2*L*x^2 ≤ 4*D := by
    nlinarith only [mul_le_mul_of_nonneg_right xu (show 0 ≤ L*x by positivity),first]
  have b := second.trans (mul_le_mul_of_nonneg_left (show D+2*L*x^2 ≤ 5*D by linarith) nn)
  by_contra! h
  nlinarith only [b,mul_pos dp (show 0 < D-5*N by linarith)]

theorem semiprime_hall_large_mass (L x D N : ℝ)
    (lp : 0 < L) (xp : 1 ≤ x) (nn : 0 ≤ N)
    (first : L*x/2 ≤ D) (second : D^2 ≤ N*(D+2*L*x^2)) :
    L/12 ≤ N := by
  have xp' : 0 < x := by linarith
  have dp : 0 < D := lt_of_lt_of_le (by positivity : 0 < L*x/2) first
  have dl : L/2 ≤ D := by nlinarith only [first,mul_le_mul_of_nonneg_left xp lp.le]
  have sq : L^2*x^2 ≤ 4*D^2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 2*D-L*x by linarith)
      (show 0 ≤ 2*D+L*x by positivity)]
  have den : 0 < D+2*L*x^2 := by positivity
  have h : L*(D+2*L*x^2) ≤ 12*D^2 := by
    nlinarith only [sq,mul_le_mul_of_nonneg_right dl dp.le]
  by_contra! no
  have b := mul_lt_mul_of_pos_right no den
  nlinarith only [second,h,b]

theorem central_bank_minimum (P : Finset ι) (I : Finset β) (c : β)
    (V : ι → Finset β) (k : ℕ)
    (hp : P.Nonempty) (hc : c ∈ I) (kp : 0 < k)
    (sub : ∀ i ∈ P, V i ⊆ I)
    (center : ∀ i ∈ P, c ∈ V i)
    (enough : ∀ i ∈ P, k ≤ (V i).card)
    (dis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint ((V i).erase c) ((V j).erase c)) :
    sInf {n : ℕ | ∃ B ⊆ I, (∀ i ∈ P, k ≤ (B ∩ V i).card) ∧ B.card = n} =
      1+P.card*(k-1) := by
  classical
  let D := fun i => (V i).erase c
  have cap (i : ι) (hi : i ∈ P) : k-1 ≤ (D i).card := by
    dsimp [D]
    rw [card_erase_of_mem (center i hi)]
    have e := enough i hi
    omega
  have hcap (i : ι) : ∃ T ⊆ D i, T.card = (if i ∈ P then k-1 else 0) := by
    apply exists_subset_card_eq
    split_ifs with hi
    · exact cap i hi
    · exact Nat.zero_le _
  choose T ts tc using hcap
  let U := P.biUnion T
  have ut : U ⊆ I := by
    apply biUnion_subset.mpr
    intro i hi
    exact (ts i).trans ((erase_subset _ _).trans (sub i hi))
  have cu : c ∉ U := by
    intro h
    obtain ⟨i,hi,ht⟩ := mem_biUnion.mp h
    exact (mem_erase.mp (ts i ht)).1 rfl
  have eqU : U.card = P.card*(k-1) := by
    rw [disjoint_bank_card P T (fun i hi j hj ne => (dis i hi j hj ne).mono (ts i) (ts j))]
    calc
      _ = ∑ _i ∈ P, (k-1) := by
        apply sum_congr rfl
        intro i hi
        rw [tc i,if_pos hi]
      _ = _ := by simp [Nat.nsmul_eq_mul]
  have top : (insert c U).card = 1+P.card*(k-1) := by rw [card_insert_of_not_mem cu,eqU]; omega
  have valid : ∀ i ∈ P, k ≤ ((insert c U) ∩ V i).card := by
    intro i hi
    have tsub : insert c (T i) ⊆ (insert c U) ∩ V i := by
      intro b hb
      rcases mem_insert.mp hb with e|e
      · subst b
        exact mem_inter.mpr ⟨mem_insert_self ..,center i hi⟩
      · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_biUnion.mpr ⟨i,hi,e⟩),mem_of_mem_erase (ts i e)⟩
    have n : c ∉ T i := fun h => (mem_erase.mp (ts i h)).1 rfl
    have h := card_le_card tsub
    rw [card_insert_of_not_mem n,tc i,if_pos hi] at h
    omega
  refine le_antisymm (Nat.sInf_le ⟨insert c U,insert_subset hc ut,valid,top⟩) ?_
  apply le_csInf
  · exact ⟨_,insert c U,insert_subset hc ut,valid,top⟩
  · rintro n ⟨B,bi,validB,rfl⟩
    let R := fun i => (B ∩ V i).erase c
    have rd (i : ι) : R i ⊆ D i := by
      intro b hb
      obtain ⟨ne,hm⟩ := mem_erase.mp hb
      exact mem_erase.mpr ⟨ne,(mem_inter.mp hm).2⟩
    have rs : P.biUnion R ⊆ B.erase c := by
      apply biUnion_subset.mpr
      intro i hi b hb
      obtain ⟨ne,hm⟩ := mem_erase.mp hb
      exact mem_erase.mpr ⟨ne,(mem_inter.mp hm).1⟩
    have ct := card_le_card rs
    rw [disjoint_bank_card P R (fun i hi j hj ne => (dis i hi j hj ne).mono (rd i) (rd j))] at ct
    by_cases bc : c ∈ B
    · have each (i : ι) (hi : i ∈ P) : k-1 ≤ (R i).card := by
        dsimp [R]
        rw [card_erase_of_mem (mem_inter.mpr ⟨bc,center i hi⟩)]
        have := validB i hi
        omega
      have h : P.card*(k-1) ≤ ∑ i ∈ P, (R i).card := by
        calc
          _ = ∑ _i ∈ P, (k-1) := by simp [Nat.nsmul_eq_mul]
          _ ≤ _ := sum_le_sum each
      rw [card_erase_of_mem bc] at ct
      have l := h.trans ct
      have bp := card_pos.mpr ⟨c,bc⟩
      omega
    · have each (i : ι) (hi : i ∈ P) : k ≤ (R i).card := by
        dsimp [R]
        rw [erase_eq_of_not_mem (fun h => bc (mem_inter.mp h).1)]
        exact validB i hi
      have h : P.card*k ≤ ∑ i ∈ P, (R i).card := by
        calc
          _ = ∑ _i ∈ P, k := by simp [Nat.nsmul_eq_mul]
          _ ≤ _ := sum_le_sum each
      rw [erase_eq_of_not_mem bc] at ct
      have pc := card_pos.mpr hp
      have e : P.card*k = P.card*(k-1)+P.card := by
        calc
          P.card*k = P.card*((k-1)+1) := by congr 1; omega
          _ = _ := by rw [Nat.mul_add,Nat.mul_one]
      have l := h.trans ct
      omega

theorem central_prime_bank_disjoint (p q b c : ℕ)
    (pp : p.Prime) (qp : q.Prime) (ne : p ≠ q)
    (pc : p ∣ c) (qc : q ∣ c) (bc : b ≠ c)
    (close : b-c < p*q ∧ c-b < p*q) :
    ¬ (p ∣ b ∧ q ∣ b) := by
  rintro ⟨pb,qb⟩
  have cop := (Nat.coprime_primes pp qp).mpr ne
  have db := cop.mul_dvd_of_dvd_of_dvd pb qb
  have dc := cop.mul_dvd_of_dvd_of_dvd pc qc
  rcases lt_or_gt_of_ne bc with h|h
  · exact (not_le_of_gt close.2) (Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub dc db))
  · exact (not_le_of_gt close.1) (Nat.le_of_dvd (Nat.sub_pos_of_lt h) (Nat.dvd_sub db dc))

theorem grouped_cycle_example :
    6*5 ∣ (210:ℕ) ∧ 35*2 ∣ (210:ℕ) ∧
    Nat.Coprime 6 35 ∧ ¬ (6*35*5 ∣ (210:ℕ)) ∧ ¬ (6*35*2 ∣ (210:ℕ)) := by
  decide +kernel

theorem lll_incidence_product (S : Finset ι) (risk : ι → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (h : ∀ i ∈ S, 0 ≤ risk i ∧ risk i ≤ 1)
    (budget : S.sum risk ≤ 1/2) :
    p ≤ (2*p)*(∏ i ∈ S, (1-risk i)) := by
  have union (T : Finset ι) (pos : ∀ i ∈ T, 0 ≤ risk i ∧ risk i ≤ 1) :
      1-T.sum risk ≤ ∏ i ∈ T, (1-risk i) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      obtain ⟨a,b⟩ := pos i (mem_insert_self ..)
      have pp := fun j hj => pos j (mem_insert_of_mem hj)
      rw [sum_insert hi,prod_insert hi]
      have k := mul_le_mul_of_nonneg_left (ih pp) (sub_nonneg.mpr b)
      have nn := sum_nonneg fun j hj => (pp j hj).1
      nlinarith only [k,mul_nonneg a nn]
  have b : (1/2:ℝ) ≤ ∏ i ∈ S, (1-risk i) := by linarith [union S h]
  nlinarith only [mul_le_mul_of_nonneg_left b hp]

theorem lll_kernel_degree_margin (e K D : ℝ)
    (ep : 1 ≤ e) (dp : 0 ≤ D) (cap : 8*e*(D+1) ≤ K) :
    e*(2*K*D+1) < K^2 := by
  have ep' : 0 < e := by linarith
  have k8 : 8*e ≤ K := by
    nlinarith only [cap,mul_nonneg ep'.le dp]
  have kpos : 0 < K := by linarith
  have k1 : 1 ≤ K := by linarith
  have d : 8*e*D ≤ K := by linarith
  have a := mul_le_mul_of_nonneg_right d kpos.le
  have b := mul_le_mul_of_nonneg_left k1 kpos.le
  nlinarith only [a,b,k8,sq_pos_of_pos kpos]

end Erdos708
