import Erdos708.AnalyticFiniteInputs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Topology.Algebra.Polynomial

namespace Erdos708
open Finset Polynomial
noncomputable section

private theorem bernoulli_nonneg (P B : Finset ℕ) (u : ℝ) (un : 0≤u) (up : u≤1) :
    0≤jointBernoulliMass P (fun _=>u) B := by
  unfold jointBernoulliMass
  exact mul_nonneg (prod_nonneg fun _ _=>un) (prod_nonneg fun _ _=>sub_nonneg.mpr up)

private theorem bernoulli_moment (P D : Finset ℕ) (u : ℝ) (sub : D⊆P) :
    (∑ B∈P.powerset,if D⊆B then jointBernoulliMass P (fun _=>u) B else 0)=u^D.card := by
  rw [joint_bernoulli_inclusion P D _ sub,prod_const]

private theorem bernoulli_total (P : Finset ℕ) (u : ℝ) :
    (∑ B∈P.powerset,jointBernoulliMass P (fun _=>u) B)=1 := by
  simpa using bernoulli_moment P ∅ u (empty_subset P)

private theorem bernoulli_cap_zero (P : Finset ℕ) :
    (∑ B∈P.powerset,jointBernoulliMass P (fun _=>0) B*min (B.card:ℝ) 2)=0 := by
  apply sum_eq_zero
  intro B hB
  by_cases e : B=∅
  · simp [e]
  · obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr e
    have z : (∏ j∈B,(0:ℝ))=0 := by
      rw [← insert_erase hi,prod_insert (not_mem_erase _ _),zero_mul]
    unfold jointBernoulliMass
    rw [z,zero_mul,zero_mul]

private theorem bernoulli_cap_one (P : Finset ℕ) (u : ℝ) :
    (∑ B∈P.powerset,jointBernoulliMass P (fun _=>u) B*min (B.card:ℝ) 1)=
      1-(1-u)^P.card := by
  classical
  let f := fun B : Finset ℕ=>jointBernoulliMass P (fun _=>u) B
  have e (B : Finset ℕ) : f B*min (B.card:ℝ) 1=if B≠∅ then f B else 0 := by
    by_cases h : B=∅
    · simp [h]
    · have n : (1:ℝ)≤B.card := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (fun z=>h (card_eq_zero.mp z)))
      simp [h,min_eq_right n]
  change (∑ B∈P.powerset,f B*min (B.card:ℝ) 1)=_
  simp_rw [e]
  rw [← sum_filter,show P.powerset.filter (fun B=>B≠∅)=P.powerset.erase ∅ by ext B; simp [and_comm]]
  have h := add_sum_erase P.powerset f (mem_powerset.mpr (empty_subset P))
  have total := bernoulli_total P u
  have emp : f ∅=(1-u)^P.card := by simp [f,jointBernoulliMass,prod_const]
  rw [emp,total] at h
  linarith

/-- Fixed-order moments cannot force the cap comparison. This is an
alternative analytic realization of §7: interpolate the Bernoulli
parameter near zero and use exchangeable product laws. All source
masks are feasible with equal costs 1/|P|. -/
theorem arbitrary_order_moment_obstruction (k : ℕ) (kp : 1≤k) :
    ∃ (P : Finset ℕ) (μ ν : Finset ℕ → ℝ), P.Nonempty ∧
      (∀ B∈P.powerset,0≤μ B ∧ 0≤ν B) ∧
      (∑ B∈P.powerset,μ B)=1 ∧ (∑ B∈P.powerset,ν B)=1 ∧
      (∀ D⊆P,D.card≤k →
        (∑ B∈P.powerset,if D⊆B then μ B else 0)=
        (∑ B∈P.powerset,if D⊆B then ν B else 0)) ∧
      (∀ B⊆P,(∑ _i∈B,(1:ℝ)/P.card)≤1) ∧
      (∑ B∈P.powerset,μ B*min (B.card:ℝ) 2)<
        ∑ B∈P.powerset,ν B*min (B.card:ℝ) 1 := by
  classical
  let S := range (k+1)
  let v := fun i : ℕ=>(i:ℝ)/k
  have kr : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have v0 : v 0=0 := by simp [v]
  have vr (i : ℕ) (hi : i∈S) : 0≤v i ∧ v i≤1 := by
    refine ⟨by positivity,(div_le_one kr).mpr ?_⟩
    exact_mod_cast (Nat.le_of_lt_succ (mem_range.mp hi))
  have inj : Set.InjOn v (↑S : Set ℕ) := by
    intro i hi j hj eq
    change (i:ℝ)/(k:ℝ)=(j:ℝ)/(k:ℝ) at eq
    have e := (div_left_inj' kr.ne').mp eq
    exact_mod_cast e
  let L := fun i : ℕ=>Lagrange.basis S v i
  let f := fun t : ℝ=>∑ i∈S.erase 0, |(L i).eval t|
  have s0 : 0∈S := mem_range.mpr (Nat.zero_lt_succ _)
  have f0 : f 0=0 := by
    apply sum_eq_zero
    intro i hi
    change |(L i).eval 0|=0
    have e := Lagrange.eval_basis_of_ne (v:=v) (s:=S) (mem_erase.mp hi).1 s0
    have eq : (L i).eval 0=0 := by simpa only [v0,L] using e
    rw [eq,abs_zero]
  have fn (t : ℝ) : 0≤f t := sum_nonneg fun _ _=>abs_nonneg _
  have fc : Continuous f := continuous_finset_sum _ fun i _=>(L i).continuous.abs
  obtain ⟨δ,dp,hδ⟩ := Metric.continuousAt_iff.mp (fc.continuousAt (x:=0))
    (1/8) (by norm_num : (0:ℝ)<1/8)
  let t := min (δ/2) (1/2:ℝ)
  have tp : 0<t := lt_min (by linarith) (by norm_num)
  have tu : t≤1 := (min_le_right _ _).trans (by norm_num)
  have td : dist t (0:ℝ)<δ := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg tp.le]
    exact (min_le_left _ _).trans_lt (by linarith)
  have small : f t<1/8 := by
    have h := hδ td
    rwa [Real.dist_eq,f0,sub_zero,abs_of_nonneg (fn t)] at h
  let a := fun i : ℕ=>(L i).eval t
  have moments (j : ℕ) (hj : j≤k) : (∑ i∈S,a i*(v i)^j)=t^j := by
    have deg : (X^j : ℝ[X]).degree < S.card := by
      rw [degree_X_pow,card_range]
      exact_mod_cast Nat.lt_succ_of_le hj
    have e := Lagrange.eq_interpolate (f:=((X:ℝ[X])^j)) inj deg
    have e' := congrArg (eval t) e
    simp only [Lagrange.interpolate_apply,eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X] at e'
    simpa [a,L,mul_comm] using e'.symm
  have sumA : (∑ i∈S,a i)=1 := by simpa using moments 0 (Nat.zero_le _)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/t)
  have Np : 0<N := by
    have h : (0:ℝ)<N := (by positivity : (0:ℝ)<1/t).trans hN
    exact_mod_cast h
  let P := range N
  have NT : 1≤(N:ℝ)*t := by
    have h := (div_lt_iff₀ tp).mp hN
    exact h.le
  let law := fun u : ℝ=>jointBernoulliMass P (fun _=>u)
  let ap := fun i : ℕ=>max (a i) 0
  let an := fun i : ℕ=>max (-a i) 0
  let m := fun B : Finset ℕ=>∑ i∈S,ap i*law (v i) B
  let n := fun B : Finset ℕ=>law t B+∑ i∈S,an i*law (v i) B
  have mp (B : Finset ℕ) : 0≤m B :=
    sum_nonneg fun i hi=>mul_nonneg (le_max_right _ _) (bernoulli_nonneg P B (v i) (vr i hi).1 (vr i hi).2)
  have np (B : Finset ℕ) : 0≤n B :=
    add_nonneg (bernoulli_nonneg P B t tp.le tu)
      (sum_nonneg fun i hi=>mul_nonneg (le_max_right _ _) (bernoulli_nonneg P B (v i) (vr i hi).1 (vr i hi).2))
  have ae (i : ℕ) : ap i-an i=a i := by
    dsimp [ap,an]
    simp only [max_def]
    split_ifs <;> linarith
  have integral (c : ℕ→ℝ) (g : Finset ℕ→ℝ) :
      (∑ B∈P.powerset,(∑ i∈S,c i*law (v i) B)*g B)=
        ∑ i∈S,c i*(∑ B∈P.powerset,law (v i) B*g B) := by
    simp only [sum_mul,mul_assoc]
    rw [sum_comm]
    simp only [← mul_sum]
  have inc (D : Finset ℕ) (ds : D⊆P) (j : D.card≤k) :
      (∑ B∈P.powerset,if D⊆B then m B else 0)=
        ∑ B∈P.powerset,if D⊆B then n B else 0 := by
    have e (c : ℕ→ℝ) :
        (∑ B∈P.powerset,if D⊆B then (∑ i∈S,c i*law (v i) B) else 0)=
          ∑ i∈S,c i*(v i)^D.card := by
      have h := integral c (fun B=>if D⊆B then 1 else 0)
      simp only [mul_ite,mul_one,mul_zero] at h
      rw [h]
      exact sum_congr rfl fun i _=>congrArg (c i * ·) (bernoulli_moment P D (v i) ds)
    have h : (∑ i∈S,ap i*(v i)^D.card)-(∑ i∈S,an i*(v i)^D.card)=t^D.card := by
      rw [← sum_sub_distrib]
      have z (i : ℕ) (hi : i∈S) : ap i*(v i)^D.card-an i*(v i)^D.card=a i*(v i)^D.card := by
        rw [← sub_mul,ae]
      rw [sum_congr rfl z,moments _ j]
    change (∑ B∈P.powerset,if D⊆B then (∑ i∈S,ap i*law (v i) B) else 0)=_
    rw [e ap]
    have q (B : Finset ℕ) : (if D⊆B then n B else 0)=
        (if D⊆B then law t B else 0)+(if D⊆B then (∑ i∈S,an i*law (v i) B) else 0) := by
      by_cases h : D⊆B <;> simp [n,h]
    simp_rw [q]
    rw [sum_add_distrib,e an,bernoulli_moment P D t ds]
    linarith only [h]
  have total : (∑ B∈P.powerset,m B)=∑ B∈P.powerset,n B := by
    simpa using inc ∅ (empty_subset P) (Nat.zero_le _)
  have nt : 1≤∑ B∈P.powerset,n B := by
    unfold n
    rw [sum_add_distrib,bernoulli_total]
    exact le_add_of_nonneg_right (sum_nonneg fun B _=>sum_nonneg fun i hi=>
      mul_nonneg (le_max_right _ _) (bernoulli_nonneg P B (v i) (vr i hi).1 (vr i hi).2))
  have smallCap : (∑ B∈P.powerset,m B*min (B.card:ℝ) 2)<1/4 := by
    change (∑ B∈P.powerset,(∑ i∈S,ap i*law (v i) B)*min (B.card:ℝ) 2)<_
    rw [integral,← add_sum_erase _ _ s0,v0,bernoulli_cap_zero,mul_zero,zero_add]
    have bd (i : ℕ) (hi : i∈S.erase 0) :
        ap i*(∑ B∈P.powerset,law (v i) B*min (B.card:ℝ) 2)≤2*|a i| := by
      have vr' := vr i (mem_erase.mp hi).2
      have x : (∑ B∈P.powerset,law (v i) B*min (B.card:ℝ) 2)≤2 := by
        calc
          _ ≤ ∑ B∈P.powerset,law (v i) B*2 :=
            sum_le_sum fun B _=>mul_le_mul_of_nonneg_left (min_le_right _ _)
              (bernoulli_nonneg P B (v i) vr'.1 vr'.2)
          _ = 2 := by rw [← sum_mul,bernoulli_total,one_mul]
      refine (mul_le_mul_of_nonneg_left x (le_max_right _ _)).trans ?_
      exact (mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
    have h := sum_le_sum bd
    rw [← mul_sum] at h
    change _≤2*f t at h
    linarith only [h,small]
  have bigCap : 1/2≤∑ B∈P.powerset,n B*min (B.card:ℝ) 1 := by
    have e : (1-t)^N≤1/2 := by
      calc
        _ ≤ (Real.exp (-t))^N := pow_le_pow_left₀ (sub_nonneg.mpr tu)
          (by linarith only [Real.add_one_le_exp (-t)]) _
        _ = Real.exp (-(N:ℝ)*t) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith only [NT])
        _ ≤ 1/2 := by
          rw [Real.exp_neg,← one_div]
          exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp (1:ℝ)])
    have bd := bernoulli_cap_one P t
    have pc : P.card=N := card_range N
    rw [pc] at bd
    have le : (∑ B∈P.powerset,law t B*min (B.card:ℝ) 1)≤
        ∑ B∈P.powerset,n B*min (B.card:ℝ) 1 := by
      apply sum_le_sum
      intro B _
      apply mul_le_mul_of_nonneg_right _ (le_min (Nat.cast_nonneg _) zero_le_one)
      exact le_add_of_nonneg_right (sum_nonneg fun i hi=>mul_nonneg (le_max_right _ _)
        (bernoulli_nonneg P B (v i) (vr i hi).1 (vr i hi).2))
    linarith only [bd,le,e]
  let z := ∑ B∈P.powerset,n B
  have zp : 0<z := by change 0<∑ B∈P.powerset,n B; linarith only [nt]
  let μ := fun B=>m B/z
  let ν := fun B=>n B/z
  refine ⟨P,μ,ν,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨0,mem_range.mpr Np⟩
  · intro B _
    exact ⟨div_nonneg (mp B) zp.le,div_nonneg (np B) zp.le⟩
  · simp only [μ,div_eq_mul_inv,← sum_mul,total]
    exact mul_inv_cancel₀ zp.ne'
  · simp only [ν,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ zp.ne'
  · intro D ds dc
    have eq (g : Finset ℕ→ℝ) (B : Finset ℕ) :
        (if D⊆B then g B/z else 0)=(if D⊆B then g B else 0)/z := by
      by_cases h : D⊆B <;> simp [h]
    change (∑ B∈P.powerset,if D⊆B then m B/z else 0)=
      ∑ B∈P.powerset,if D⊆B then n B/z else 0
    simp_rw [eq]
    simp only [div_eq_mul_inv,← sum_mul,inc D ds dc]
  · intro B bs
    have h : (B.card:ℝ)≤P.card := Nat.cast_le.mpr (card_le_card bs)
    have pn : (0:ℝ)<P.card := by simpa [P] using (show (0:ℝ)<N by exact_mod_cast Np)
    simp only [sum_const,nsmul_eq_mul]
    simpa [div_eq_mul_inv] using (div_le_one pn).mpr h
  · have h : (∑ B∈P.powerset,m B*min (B.card:ℝ) 2)<
        ∑ B∈P.powerset,n B*min (B.card:ℝ) 1 := by linarith only [smallCap,bigCap]
    have e := div_lt_div_of_pos_right h zp
    have eq (g : Finset ℕ→ℝ) (c : ℝ) :
        (∑ B∈P.powerset,g B/z*min (B.card:ℝ) c)=
          (∑ B∈P.powerset,g B*min (B.card:ℝ) c)/z := by
      simp only [div_eq_mul_inv,sum_mul]
      exact sum_congr rfl fun B _=>by ring
    change (∑ B∈P.powerset,m B/z*min (B.card:ℝ) 2)<
      ∑ B∈P.powerset,n B/z*min (B.card:ℝ) 1
    rw [eq,eq]
    exact e

end
end Erdos708
