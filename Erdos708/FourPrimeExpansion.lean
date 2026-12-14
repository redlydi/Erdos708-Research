import Erdos708.AnchorFamilies
import Erdos708.Overlap
import Erdos708.GroupAndBankBounds
import Erdos708.PrimeLog

namespace Erdos708
open Finset

set_option maxHeartbeats 4000000 in
/-- Lemma A1 with an explicit finite constant in the expansion ratio. -/
private theorem semiprime_real_expansion (T : Finset (ℕ×ℕ)) (s L : ℕ) (K : ℝ) (Kn : 0 ≤ K)
    (large : 4≤L)
    (prime : ∀ i∈T,i.1.Prime ∧ i.2.Prime)
    (ordered : ∀ i∈T,i.1 ≤ i.2)
    (bound : ∀ i∈T,i.1*i.2≤L)
    (budget : 48*(6+2*Real.log 4)*(K:ℝ)*
      (1+∑ p∈T.image Prod.fst,1/(p:ℝ))≤Real.log L) :
    K*T.card≤(T.biUnion (fun i=>(window s L).filter (i.1∣·))).card := by
  classical
  let S := T.image Prod.fst
  let C := fun p : ℕ=>(window s L).filter (p∣·)
  let x : ℝ := ∑ p∈S,1/(p:ℝ)
  let D : ℝ := ∑ p∈S,((C p).card:ℝ)
  let N : ℝ := (S.biUnion C).card
  let B : ℝ := 6+2*Real.log 4
  have Lp : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have logp : 0<Real.log (L:ℝ) := Real.log_pos (by exact_mod_cast (show 1<L by omega))
  have Bp : 0<B := by
    dsimp [B]
    have h := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
    linarith
  have pData (p : ℕ) (hp : p∈S) : p.Prime ∧ p*p≤L := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact ⟨(prime i hi).1,(Nat.mul_le_mul_left _ (ordered i hi)).trans (bound i hi)⟩
  have union : T.biUnion (fun i=>C i.1)=S.biUnion C := by
    ext b
    simp only [mem_biUnion, S,mem_image]
    constructor
    · rintro ⟨i,hi,hb⟩
      exact ⟨i.1,⟨i,hi,rfl⟩,hb⟩
    · rintro ⟨p,⟨i,hi,rfl⟩,hb⟩
      exact ⟨i,hi,hb⟩
  by_cases emp : T.Nonempty
  swap
  · simp [not_nonempty_iff_eq_empty.mp emp]
  have sn : S.Nonempty := emp.image _
  have xp : 0<x := by
    obtain ⟨p,hp⟩ := sn
    have pr : (0:ℝ)<p := by exact_mod_cast (pData p hp).1.pos
    exact lt_of_lt_of_le (by positivity : (0:ℝ)<1/(p:ℝ))
      (single_le_sum (f:=fun p=>1/(p:ℝ)) (fun _ _=>by positivity) hp)
  have first : (L:ℝ)*x/2≤D := by
    dsimp [x,D]
    rw [mul_sum,div_eq_mul_inv _ 2,sum_mul]
    apply sum_le_sum
    intro p hp
    have pp := (pData p hp).1
    have pr : (0:ℝ)<p := by exact_mod_cast pp.pos
    have two : 2*p≤L := (Nat.mul_le_mul_right p pp.two_le).trans (pData p hp).2
    have lo := (countLevel_window_error s L p pp.pos).1
    have loR : ((L/p:ℕ):ℝ)≤(C p).card := by exact_mod_cast lo
    have fl : (L:ℝ)/p<((L/p:ℕ):ℝ)+1 := by
      apply (div_lt_iff₀ pr).mpr
      exact_mod_cast (Nat.div_lt_iff_lt_mul pp.pos).mp (Nat.lt_succ_self (L/p))
    have big : 2≤(L:ℝ)/p := (le_div_iff₀ pr).mpr (by exact_mod_cast two)
    rw [show (L:ℝ)*(1/(p:ℝ))*2⁻¹=(L:ℝ)/p/2 by ring]
    linarith only [loR,fl,big]
  have cross (p q : ℕ) (hp : p∈S) (hq : q∈S) (ne : p≠q) :
      ((C p∩C q).card:ℝ)≤2*(L:ℝ)/((p:ℝ)*q) := by
    have pp := (pData p hp).1
    have qp := (pData q hq).1
    have cop : p.Coprime q := pp.coprime_iff_not_dvd.mpr
      (fun h=>ne ((Nat.prime_dvd_prime_iff_eq pp qp).mp h))
    have pq : p*q≤L := by
      rcases le_total p q with h|h
      · exact (Nat.mul_le_mul_right q h).trans (pData q hq).2
      · exact (Nat.mul_le_mul_left p h).trans (pData p hp).2
    have sub : C p∩C q⊆(window s L).filter (fun b=>p∣b ∧ q∣b) := by
      intro b hb
      obtain ⟨h1,h2⟩ := mem_inter.mp hb
      exact mem_filter.mpr ⟨(mem_filter.mp h1).1,(mem_filter.mp h1).2,(mem_filter.mp h2).2⟩
    have h := (card_le_card sub).trans (count_common_multiples s L p q pp.pos qp.pos)
    rw [cop.lcm_eq_mul] at h
    have hR : ((C p∩C q).card:ℝ)≤((L/(p*q):ℕ):ℝ)+1 := by exact_mod_cast h
    have pr : (0:ℝ)<(p:ℝ)*q := by exact_mod_cast (Nat.mul_pos pp.pos qp.pos)
    have fl : ((L/(p*q):ℕ):ℝ)≤(L:ℝ)/((p:ℝ)*q) :=
      (le_div_iff₀ pr).mpr (by exact_mod_cast Nat.div_mul_le_self L (p*q))
    have big : 1≤(L:ℝ)/((p:ℝ)*q) := (le_div_iff₀ pr).mpr (by simpa using (show ((p:ℝ)*q)≤L by exact_mod_cast pq))
    rw [mul_div_assoc]
    linarith only [hR,fl,big]
  have second : D^2≤N*(D+2*(L:ℝ)*x^2) := by
    have moment := family_union_second_moment S C
    apply moment.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have point (p : ℕ) (hp : p∈S) :
        (∑ q∈S,((C p∩C q).card:ℝ))≤(C p).card+
          ∑ q∈S,2*(L:ℝ)/((p:ℝ)*q) := by
      rw [← sum_erase_add _ _ hp]
      simp only [inter_self]
      have h : (∑ q∈S.erase p,((C p∩C q).card:ℝ))≤∑ q∈S,2*(L:ℝ)/((p:ℝ)*q) := by
        apply (sum_le_sum (fun q hq=>cross p q hp (mem_of_mem_erase hq)
          (Ne.symm (mem_erase.mp hq).1))).trans
        exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _=>by positivity)
      linarith
    calc
      _ ≤ ∑ p∈S, (((C p).card:ℝ)+∑ q∈S,2*(L:ℝ)/((p:ℝ)*q)) := sum_le_sum point
      _ = _ := by
        rw [sum_add_distrib]
        congr 1
        dsimp [x]
        rw [pow_two,sum_mul_sum,mul_sum]
        apply sum_congr rfl
        intro p hp
        rw [mul_sum]
        apply sum_congr rfl
        intro q hq
        ring
  have fibre (p : ℕ) (hp : p∈S) :
      ((T.filter (fun i=>i.1=p)).card:ℝ)≤4*B*(L:ℝ)/(p*Real.log L) := by
    let Y := L/p+1
    have pp := (pData p hp).1
    have ple : p≤L/p := (Nat.le_div_iff_mul_le pp.pos).mpr (pData p hp).2
    have y2 : 1<Y := by have := pp.two_le; dsimp [Y]; omega
    have subsetCount : (T.filter (fun i=>i.1=p)).card≤(primesTo Y).card := by
      apply card_le_card_of_injOn Prod.snd
      · intro i hi
        have hh := mem_filter.mp hi
        have h := bound i hh.1
        rw [hh.2] at h
        have le : i.2≤L/p := (Nat.le_div_iff_mul_le pp.pos).mpr (by simpa [Nat.mul_comm] using h)
        exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [Y]; omega),(prime i hh.1).2⟩
      · intro i hi j hj eq
        apply Prod.ext
        · exact (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
        · exact eq
    have logY : Real.log (L:ℝ)≤2*Real.log (Y:ℝ) := by
      have h : L≤Y^2 := by
        have t := (Nat.div_lt_iff_lt_mul pp.pos).mp (Nat.lt_succ_self (L/p))
        have py : p≤Y := by dsimp [Y]; omega
        exact le_of_lt (t.trans_le (by simpa [pow_two] using Nat.mul_le_mul_left Y py))
      have hh := Real.log_le_log Lp (show (L:ℝ)≤(Y:ℝ)^2 by exact_mod_cast h)
      rw [Real.log_pow] at hh
      norm_num at hh
      exact hh
    have pr : (0:ℝ)<p := by exact_mod_cast pp.pos
    have yp : 0<Real.log (Y:ℝ) := Real.log_pos (by exact_mod_cast y2)
    have yb : (Y:ℝ)≤2*(L:ℝ)/p := by
      have f : ((L/p:ℕ):ℝ)≤(L:ℝ)/p :=
        (le_div_iff₀ pr).mpr (by exact_mod_cast Nat.div_mul_le_self L p)
      have h : 1≤(L:ℝ)/p := (le_div_iff₀ pr).mpr
        (by simpa using (show (p:ℝ)≤L by exact_mod_cast (show p≤L from (Nat.le_mul_of_pos_right p pp.pos).trans (pData p hp).2)))
      dsimp [Y]
      push_cast
      rw [mul_div_assoc]
      linarith only [f,h]
    have cnt := prime_count_log_bound Y y2
    have t1 := mul_le_mul_of_nonneg_right
      (show ((T.filter (fun i=>i.1=p)).card:ℝ)≤1+((primesTo Y).card:ℝ) by
        have h : ((T.filter (fun i=>i.1=p)).card:ℝ)≤(primesTo Y).card := by exact_mod_cast subsetCount
        linarith) yp.le
    have t2 := mul_le_mul_of_nonneg_left logY (show 0≤((T.filter (fun i=>i.1=p)).card:ℝ) by positivity)
    have t3 := mul_le_mul_of_nonneg_left yb Bp.le
    apply (le_div_iff₀ (mul_pos pr logp)).mpr
    have h : ((T.filter (fun i=>i.1=p)).card:ℝ)*Real.log L≤4*B*(L:ℝ)/p := by
      dsimp [B] at t3 ⊢
      linarith only [t1,t2,t3,cnt,show 2*((6+2*Real.log 4)*(2*(L:ℝ)/p))=4*(6+2*Real.log 4)*(L:ℝ)/p by ring]
    have h' := mul_le_mul_of_nonneg_right h pr.le
    rw [div_mul_cancel₀ _ pr.ne'] at h'
    convert h' using 1 <;> ring
  have count : (T.card:ℝ)≤4*B*(L:ℝ)*x/Real.log L := by
    have eq : (T.card:ℝ)=∑ p∈S,((T.filter (fun i=>i.1=p)).card:ℝ) := by
      exact_mod_cast (card_eq_sum_card_image Prod.fst T)
    rw [eq]
    refine (sum_le_sum fibre).trans_eq ?_
    dsimp [x]
    rw [mul_sum,div_eq_mul_inv _ (Real.log L),sum_mul]
    apply sum_congr rfl
    intro p hp
    ring
  have nn : 0≤N := Nat.cast_nonneg _
  have bud : 48*B*(K:ℝ)*(1+x)≤Real.log L := budget
  have tc : (K:ℝ)*T.card≤N := by
    have h := mul_le_mul_of_nonneg_left count Kn
    by_cases small : x≤1
    · have a := semiprime_hall_small_mass (L:ℝ) x D N Lp xp small nn first second
      have b : 48*B*(K:ℝ)≤Real.log L := by
        nlinarith only [bud,mul_nonneg (show 0≤48*B*(K:ℝ) by positivity) xp.le]
      have c : (K:ℝ)*(4*B*(L:ℝ)*x/Real.log L)≤(L:ℝ)*x/12 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ logp).mpr
        have z := mul_le_mul_of_nonneg_right b (show 0≤(L:ℝ)*x by positivity)
        linarith only [show 12*((K:ℝ)*(4*B*(L:ℝ)*x))≤((L:ℝ)*x)*Real.log L by
          convert z using 1 <;> ring]
      linarith only [h,c,a,first,mul_nonneg Lp.le xp.le]
    · have largeX : 1≤x := le_of_lt (lt_of_not_ge small)
      have a := semiprime_hall_large_mass (L:ℝ) x D N Lp largeX nn first second
      have b : 48*B*(K:ℝ)*x≤Real.log L := by
        nlinarith only [bud,show 0≤48*B*(K:ℝ) by positivity]
      have c : (K:ℝ)*(4*B*(L:ℝ)*x/Real.log L)≤(L:ℝ)/12 := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ logp).mpr
        have z := mul_le_mul_of_nonneg_right b Lp.le
        linarith only [show 12*((K:ℝ)*(4*B*(L:ℝ)*x))≤(L:ℝ)*Real.log L by
          convert z using 1 <;> ring]
      exact h.trans (c.trans a)
  change K*T.card≤(T.biUnion (fun i=>C i.1)).card
  rw [union]
  exact tc

theorem semiprime_window_expansion (T : Finset (ℕ×ℕ)) (s L K : ℕ)
    (large : 4≤L)
    (prime : ∀ i∈T,i.1.Prime ∧ i.2.Prime)
    (ordered : ∀ i∈T,i.1 ≤ i.2)
    (bound : ∀ i∈T,i.1*i.2≤L)
    (budget : 48*(6+2*Real.log 4)*(K:ℝ)*
      (1+∑ p∈T.image Prod.fst,1/(p:ℝ))≤Real.log L) :
    K*T.card≤(T.biUnion (fun i=>(window s L).filter (i.1∣·))).card := by
  exact_mod_cast semiprime_real_expansion T s L K (Nat.cast_nonneg _) large prime ordered bound budget


/-- Lemma A1 with a universal positive constant, for all shifts and all
families simultaneously. No bound on the reciprocal mass is assumed. -/
theorem semiprime_uniform_rate :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (L s : ℕ) (T : Finset (ℕ×ℕ)),
      N ≤ L → (∀ i ∈ T, i.1.Prime ∧ i.2.Prime) →
      (∀ i ∈ T, i.1 ≤ i.2) → (∀ i ∈ T, i.1*i.2 ≤ L) →
      c * Real.log L / Real.log (Real.log L) * T.card ≤
        ((T.biUnion (fun i => (window s L).filter (i.1 ∣ ·))).card:ℝ) := by
  let B := 6+2*Real.log 4
  let C := 2+Real.log 4/Real.log 2-Real.log (Real.log 2)
  have bp : 0 < B := by
    dsimp [B]
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  obtain ⟨n,hn⟩ := exists_nat_ge (Real.exp (Real.exp (max 1 C)))
  refine ⟨1/(96*B),by positivity,max 4 n,?_⟩
  intro L s T big prime ordered bound
  have four : 4 ≤ L := (le_max_left _ _).trans big
  have nl : n ≤ L := (le_max_right _ _).trans big
  have ll : max 1 C ≤ Real.log (Real.log L) := by
    have h := Real.log_le_log (Real.exp_pos _) (hn.trans (show (n:ℝ) ≤ L by exact_mod_cast nl))
    rw [Real.log_exp] at h
    have h' := Real.log_le_log (Real.exp_pos _) h
    rwa [Real.log_exp] at h'
  have pos : 0 < Real.log (Real.log L) := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ll)
  have lp : 0 < Real.log L := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have sub : T.image Prod.fst ⊆ primesTo L := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
      ((Nat.le_mul_of_pos_right _ (prime i hi).2.pos).trans (bound i hi))),(prime i hi).1⟩
  have mass : 1+(∑ p ∈ T.image Prod.fst, 1/(p:ℝ)) ≤ 2*Real.log (Real.log L) := by
    have h := (le_max_right 1 C).trans ll
    dsimp [C] at h
    have u := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => 1/(p:ℝ)) sub
      (fun _ _ _ => by positivity)
    linarith only [h,u,prime_reciprocal_loglog_upper L (by omega)]
  let K := 1/(96*B) * Real.log L / Real.log (Real.log L)
  have kp : 0 ≤ K := by dsimp [K]; positivity
  apply semiprime_real_expansion T s L K kp four prime ordered bound
  refine (mul_le_mul_of_nonneg_left mass (show 0 ≤ 48*B*K by positivity)).trans_eq ?_
  change 48*B*K*(2*Real.log (Real.log L)) = Real.log L
  dsimp [K]
  field_simp
  <;> ring

end Erdos708
