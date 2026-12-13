import Erdos708.XorAndTriggerBounds
import Erdos708.FractionalVariance
import Erdos708.WeightedExponential

namespace Erdos708
open Finset

variable {ι : Type*} [DecidableEq ι]

-- The discarded even suffix has failed its own budget, but every
-- strictly shorter even descending suffix passed.
def criticalSuffix (x : ℕ → ℝ) (D : Finset ℕ) (m : ℕ) : Prop :=
  m ∈ D ∧ (∀ i ∈ D, m ≤ i) ∧ D.card % 2 = 0 ∧
  1 < D.sum x+x m ∧
  (∀ k ∈ D, m < k → (D.filter (fun j => k ≤ j)).card % 2 = 0 →
    (D.filter (fun j => k ≤ j)).sum x+x k ≤ 1)

theorem critical_suffix_location (B D : Finset ℕ) (x : ℕ → ℝ) (m : ℕ)
    (sub : D ⊆ B) (pos : ∀ i ∈ B, 0 ≤ x i) (order : Monotone x)
    (budget : B.sum x ≤ 1) (stop : criticalSuffix x D m) :
    D = B.filter (fun i => m ≤ i) := by
  rcases stop with ⟨hm,least,even,bad,prior⟩
  ext i
  constructor
  · intro hi
    exact mem_filter.mpr ⟨sub hi,least i hi⟩
  · intro hi
    obtain ⟨ib,mi⟩ := mem_filter.mp hi
    by_contra nd
    have inc : insert i D ⊆ B := insert_subset ib sub
    have h := sum_le_sum_of_subset_of_nonneg inc (fun j hj _ => pos j hj)
    rw [sum_insert nd] at h
    have e := order mi
    linarith

theorem unique_critical_suffix (B D E : Finset ℕ) (x : ℕ → ℝ) (m n : ℕ)
    (ds : D ⊆ B) (es : E ⊆ B) (pos : ∀ i ∈ B, 0 ≤ x i)
    (order : Monotone x) (budget : B.sum x ≤ 1)
    (sd : criticalSuffix x D m) (se : criticalSuffix x E n) :
    D=E ∧ m=n := by
  have d := critical_suffix_location B D x m ds pos order budget sd
  have e := critical_suffix_location B E x n es pos order budget se
  have eq : m=n := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with h|h
    · have inside : n ∈ D := by
        rw [d]
        exact mem_filter.mpr ⟨es se.1,h.le⟩
      have same : D.filter (fun j => n ≤ j) = E := by
        rw [d,e]
        ext j
        simp only [mem_filter]
        constructor
        · exact fun z => ⟨z.1.1,z.2⟩
        · exact fun z => ⟨⟨z.1,h.le.trans z.2⟩,z.2⟩
      have prior := sd.2.2.2.2 n inside h
      rw [same] at prior
      exact (not_le_of_gt se.2.2.2.1) (prior se.2.2.1)
    · have inside : m ∈ E := by
        rw [e]
        exact mem_filter.mpr ⟨ds sd.1,h.le⟩
      have same : E.filter (fun j => m ≤ j) = D := by
        rw [e,d]
        ext j
        simp only [mem_filter]
        constructor
        · exact fun z => ⟨z.1.1,z.2⟩
        · exact fun z => ⟨⟨z.1,h.le.trans z.2⟩,z.2⟩
      have prior := se.2.2.2.2 m inside h
      rw [same] at prior
      exact (not_le_of_gt sd.2.2.2.1) (prior sd.2.2.1)
  refine ⟨?_,eq⟩
  rw [d,e,eq]

theorem critical_suffix_average (S : Finset ι) (p A : ι → ℝ) (empty distinguished : ι)
    (mass : S.sum p = 1)
    (point : ∀ i ∈ S, A i = (if i=empty then 0 else 1)+(if i=distinguished then 1 else 0)) :
    (∑ i ∈ S, p i*A i) =
      1-(∑ i ∈ S, if i=empty then p i else 0)+
        ∑ i ∈ S, if i=distinguished then p i else 0 := by
  have e : (∑ i ∈ S, p i*A i) =
      ∑ i ∈ S, (p i-(if i=empty then p i else 0)+(if i=distinguished then p i else 0)) := by
    apply sum_congr rfl
    intro i hi
    rw [point i hi]
    by_cases a : i=empty <;> by_cases b : i=distinguished <;> simp only [if_pos,if_neg,a,b] <;> ring
  rw [e,sum_add_distrib,sum_sub_distrib,mass]

theorem xor_no_selection_exp (B : Finset ι) (w : ι → ℝ)
    (pos : ∀ i ∈ B, 0 ≤ w i ∧ w i ≤ 1) :
    (∏ i ∈ B, (1-w i)) ≤ Real.exp (-B.sum w) := by
  rw [← sum_neg_distrib,Real.exp_sum]
  exact prod_le_prod (fun i hi => sub_nonneg.mpr (pos i hi).2)
    (fun i _ => by simpa [add_comm,sub_eq_add_neg] using Real.add_one_le_exp (-w i))

theorem xor_exponential_constants :
    (4:ℝ) < Real.exp (3/2) ∧ (8/3:ℝ) < Real.exp 1 := by
  have a : (9/8:ℝ) ≤ Real.exp (1/8) := by
    linarith [Real.add_one_le_exp (1/8)]
  have b : (33/32:ℝ) ≤ Real.exp (1/32) := by
    linarith [Real.add_one_le_exp (1/32)]
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 9/8) a 12
  have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 33/32) b 32
  rw [← Real.exp_nat_mul] at h₁ h₂
  norm_num at h₁ h₂
  constructor <;> linarith only [h₁,h₂]

theorem xor_exponential_correction (V : ℝ) (vp : 0 ≤ V) :
    min (V/2) (Real.exp (-1)) ≤ (1-Real.exp (-2*V))/2 := by
  have cn := xor_exponential_constants
  have b : Real.exp (-(3/2)) ≤ 1/4 := by
    rw [Real.exp_neg]
    simpa only [one_div] using (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 4)).mpr cn.1.le
  have c : Real.exp (-1) ≤ 3/8 := by
    rw [Real.exp_neg]
    have e := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num : (0:ℝ) < 8/3)).mpr cn.2.le
    norm_num at e ⊢
    exact e
  by_cases h : V ≤ 3/4
  · let a := 1-4*V/3
    let z := 4*V/3
    have sec := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-(3/2):ℝ))
      (show 0 ≤ a by dsimp [a]; linarith) (show 0 ≤ z by dsimp [z]; linarith)
      (show a+z=1 by dsimp [a,z]; ring)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at sec
    have eq : z*(-(3/2)) = -2*V := by dsimp [z]; ring
    rw [eq] at sec
    have hh := mul_le_mul_of_nonneg_left b (show 0 ≤ z by dsimp [z]; linarith)
    have bound : Real.exp (-2*V) ≤ 1-V := by dsimp [a,z] at sec hh; linarith
    exact (min_le_left _ _).trans (by linarith)
  · have e : Real.exp (-2*V) ≤ Real.exp (-(3/2)) := Real.exp_le_exp.mpr (by linarith)
    exact (min_le_right _ _).trans (by linarith)

theorem xor_union_error_exp (B : Finset ι) (w : ι → ℝ)
    (pos : ∀ i ∈ B, 0 ≤ w i ∧ w i ≤ 1) :
    min (B.sum w) 1-1+∏ i ∈ B, (1-w i) ≤ Real.exp (-1) := by
  let W := B.sum w
  have wp : 0 ≤ W := sum_nonneg fun i hi => (pos i hi).1
  have h := xor_no_selection_exp B w pos
  change (∏ i ∈ B, (1-w i)) ≤ Real.exp (-W) at h
  change min W 1-1+∏ i ∈ B, (1-w i) ≤ Real.exp (-1)
  rcases le_total W 1 with small|big
  · have sec := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-1:ℝ))
      (sub_nonneg.mpr small) wp (show 1-W+W=1 by ring)
    simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one,mul_neg] at sec
    have e := mul_le_of_le_one_left (Real.exp_pos (-1)).le small
    rw [min_eq_left small]
    linarith
  · rw [min_eq_right big]
    have b := Real.exp_le_exp.mpr (show -W ≤ (-1:ℝ) by linarith)
    linarith

theorem xor_target_from_union (B : Finset ι) (w : ι → ℝ) (P Q : ℝ)
    (pos : ∀ i ∈ B, 0 ≤ w i ∧ w i ≤ 1)
    (hP : 1-∏ i ∈ B, (1-w i) ≤ P)
    (hQ : 1-∏ i ∈ B, (1-2*w i*(1-w i)) ≤ Q) :
    B.sum w-P-Q/2 ≤ max (B.sum w-1) 0 := by
  let V := ∑ i ∈ B, w i*(1-w i)
  let θ := fun i => 2*w i*(1-w i)
  have vp : 0 ≤ V := sum_nonneg fun i hi => mul_nonneg (pos i hi).1 (sub_nonneg.mpr (pos i hi).2)
  have th (i : ι) (hi : i ∈ B) : 0 ≤ θ i ∧ θ i ≤ 1 := by
    dsimp [θ]
    have q := mul_nonneg (pos i hi).1 (sub_nonneg.mpr (pos i hi).2)
    constructor <;> nlinarith [sq_nonneg (w i-1/2)]
  have sumTheta : B.sum θ = 2*V := by
    unfold V
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by dsimp [θ]; ring
  have q := xor_no_selection_exp B θ th
  rw [sumTheta] at q
  have hq : (1-Real.exp (-2*V))/2 ≤ Q/2 := by
    change (∏ i ∈ B, (1-2*w i*(1-w i))) ≤ Real.exp (-(2*V)) at q
    rw [show -(2*V) = -2*V by ring] at q
    linarith only [q,hQ]
  have a := fractional_variance_bound B w pos
  have av : min (B.sum w) 1-1+∏ i ∈ B, (1-w i) ≤ V/2 := by
    change _ ≤ (∑ i ∈ B, w i*(1-w i))/2
    linarith only [a]
  have b := xor_union_error_exp B w pos
  have c := xor_exponential_correction V vp
  have d : min (B.sum w) 1-1+∏ i ∈ B, (1-w i) ≤ Q/2 :=
    (le_min av b).trans (c.trans hq)
  have h : B.sum w-max (B.sum w-1) 0 = min (B.sum w) 1 := by
    simp only [max_def,min_def]
    split_ifs <;> linarith
  linarith only [d,h,hP]

theorem xor_core_hinges (B : Finset ι) (w : ι → ℝ) (s : ℝ)
    (sp : 0 ≤ s) (su : s < 1) (pos : ∀ i ∈ B, 0 ≤ w i ∧ w i ≤ 1) :
    let d := 1-s
    let u := fun i => min (w i/d) 1
    let b := fun i => max (w i-d) 0
    let U := B.sum u
    let A := B.sum b
    max (s+B.sum w-1) 0 = A+d*max (U-1) 0 ∧
      max (s+B.sum w-2) 0 ≤ A+d*max (U-2) 0 ∧
      (2 ≤ s+B.sum w → 2 ≤ U) := by
  intro d u b U A
  have dp : 0 < d := by dsimp [d]; linarith
  have up (i : ι) (hi : i ∈ B) : 0 ≤ u i ∧ u i ≤ 1 :=
    ⟨le_min (div_nonneg (pos i hi).1 dp.le) zero_le_one,min_le_right _ _⟩
  have bp (i : ι) (hi : i ∈ B) : 0 ≤ b i := le_max_right _ _
  have An : 0 ≤ A := sum_nonneg bp
  have splitW : B.sum w = A+d*U := by
    dsimp [A,U]
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i hi => xor_core_price_split d (w i) dp (pos i hi).1
  have big (i : ι) (hi : i ∈ B) (h : 0 < b i) : u i = 1 := by
    have h' : d < w i := by
      by_contra! hn
      have : b i = 0 := max_eq_right (sub_nonpos.mpr hn)
      linarith
    exact min_eq_right ((le_div_iff₀ dp).2 (by linarith))
  have Asmall : U < 1 → A=0 := by
    intro h
    apply sum_eq_zero
    intro i hi
    by_contra ne
    have e := big i hi (lt_of_le_of_ne (bp i hi) (Ne.symm ne))
    have q := single_le_sum (fun i hi => (up i hi).1) hi
    change u i ≤ U at q
    linarith
  have Amedium : U < 2 → A ≤ s := by
    intro h
    by_cases any : ∃ i ∈ B, 0 < b i
    · obtain ⟨i,hi,bi⟩ := any
      have ui := big i hi bi
      have other (j : ι) (hj : j ∈ B) (ne : j ≠ i) : b j=0 := by
        by_contra nz
        have uj := big j hj (lt_of_le_of_ne (bp j hj) (Ne.symm nz))
        have sub : ({i,j}:Finset ι) ⊆ B := insert_subset hi (singleton_subset_iff.mpr hj)
        have e := sum_le_sum_of_subset_of_nonneg (f := u) sub (fun j hj _ => (up j hj).1)
        rw [sum_insert (by simpa using Ne.symm ne),sum_singleton,ui,uj] at e
        change (1:ℝ)+1 ≤ U at e
        linarith
      have e : A = b i := sum_eq_single_of_mem i hi other
      rw [e]
      change max (w i-d) 0 ≤ s
      exact max_le (by dsimp [d]; linarith [(pos i hi).2]) sp
    · have e : A=0 := sum_eq_zero fun i hi =>
        le_antisymm (le_of_not_gt fun hp => any ⟨i,hi,hp⟩) (bp i hi)
      linarith
  rw [splitW]
  refine ⟨?_,?_,?_⟩
  · rcases le_total 1 U with h|h
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_left (by
        have e := mul_nonneg dp.le (sub_nonneg.mpr h)
        dsimp [d] at e ⊢
        nlinarith)]
      dsimp [d]
      ring
    · by_cases eq : U=1
      · rw [eq]
        simp only [sub_self,max_self,mul_zero,add_zero]
        rw [max_eq_left (by dsimp [d]; linarith)]
        dsimp [d]
        ring
      · have e := Asmall (lt_of_le_of_ne h eq)
        rw [e,max_eq_right (sub_nonpos.mpr h),mul_zero,add_zero,
          max_eq_right (by have a := mul_nonpos_of_nonneg_of_nonpos dp.le (sub_nonpos.mpr h); dsimp [d] at a ⊢; nlinarith)]
  · have h : d*(U-2) ≤ d*max (U-2) 0 := mul_le_mul_of_nonneg_left (le_max_left _ _) dp.le
    have hn : 0 ≤ A+d*max (U-2) 0 := add_nonneg An (mul_nonneg dp.le (le_max_right _ _))
    apply max_le _ hn
    dsimp [d] at h ⊢
    nlinarith
  · intro h
    by_contra hn
    have small : U < 2 := lt_of_not_ge hn
    have am := Amedium small
    have t := mul_pos dp (sub_pos.mpr small)
    dsimp [d] at t h
    nlinarith

end Erdos708
