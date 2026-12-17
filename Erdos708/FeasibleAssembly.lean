import Erdos708.OrderedMixed
import Erdos708.HighMomentIntegration
import Erdos708.IndependentCoverage

namespace Erdos708
open Finset
noncomputable section

/-- The exact core-zero normalization in §1, used to lift the binary
and mixed certificates of §4 to every unsaturated core. -/
theorem feasible_core_normalization (P : Finset ℕ) (x w : ℕ → ℝ) (s : ℝ)
    (sp : 0≤s) (su : s<1) (xp : ∀ i∈P,0≤x i ∧ x i≤1)
    (wp : ∀ i∈P,0≤w i ∧ w i≤1)
    (a : Finset ℕ→ℝ)
    (supp : ∀ D,a D≠0 → D.Nonempty ∧ D⊆P ∧ D.sum x≤1)
    (upper : ∀ B⊆P,booleanValue a B≤max (B.sum (fun i=>min (w i/(1-s)) 1)-1) 0)
    (lower : ∀ B⊆P,B.sum x≤1 →
      max (B.sum (fun i=>min (w i/(1-s)) 1)-2) 0≤booleanValue a B) :
    ∃ g : Finset ℕ→ℝ,
      (∀ D,g D≠0 → D.Nonempty ∧ D⊆P ∧ D.sum x≤1) ∧
      (∀ B⊆P,booleanValue g B≤max (s+B.sum w-1) 0) ∧
      (∀ B⊆P,B.sum x≤1 → max (s+B.sum w-2) 0≤booleanValue g B) ∧
      (∀ D⊆P,D.sum x≤1 → |g D|≤3^D.card) := by
  classical
  let d := 1-s
  let v := fun i=>min (w i/d) 1
  let b := fun i=>max (w i-d) 0
  have dp : 0<d := by dsimp [d]; linarith
  have du : d≤1 := by dsimp [d]; linarith
  have bn (i : ℕ) : 0≤b i := le_max_right _ _
  have vn (i : ℕ) (hi : i∈P) : 0≤v i :=
    le_min (div_nonneg (wp i hi).1 dp.le) zero_le_one
  have dec (i : ℕ) : w i=b i+d*v i := by
    by_cases h : w i≤d
    · have l : w i/d≤1 := (div_le_one dp).mpr h
      dsimp [b,v]
      rw [max_eq_right (sub_nonpos.mpr h),min_eq_left l,zero_add]
      field_simp
    · have l : 1≤w i/d := (le_div_iff₀ dp).mpr (by linarith)
      dsimp [b,v]
      rw [max_eq_left (by linarith : 0≤w i-d),min_eq_right l,mul_one]
      ring
  have decomp (B : Finset ℕ) : B.sum w=B.sum b+d*B.sum v := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _=>dec i
  have hinge (B : Finset ℕ) (hb : B⊆P) :
      max (s+B.sum w-1) 0=B.sum b+d*max (B.sum v-1) 0 := by
    have bp : 0≤B.sum b := sum_nonneg fun i _=>bn i
    by_cases h : B.sum b=0
    · rw [decomp,h,zero_add,show s+d*B.sum v-1=d*(B.sum v-1) by dsimp [d]; ring]
      by_cases h : 0≤B.sum v-1
      · rw [max_eq_left h,max_eq_left (mul_nonneg dp.le h),zero_add]
      · have h' : B.sum v-1≤0 := le_of_not_ge h
        rw [max_eq_right h',max_eq_right (mul_nonpos_of_nonneg_of_nonpos dp.le h'),mul_zero,zero_add]
    · obtain ⟨i,hi,ne⟩ := exists_ne_zero_of_sum_ne_zero h
      have iw : d<w i := by
        exact lt_of_not_ge (fun e=>ne (max_eq_right (sub_nonpos.mpr e)))
      have iv : v i=1 := min_eq_right ((le_div_iff₀ dp).mpr (by linarith))
      have vs : 1≤B.sum v := by
        rw [← iv]
        exact single_le_sum (fun i hi=>vn i (hb hi)) hi
      rw [decomp,max_eq_left (by dsimp [d] at *; nlinarith [mul_nonneg dp.le (sub_nonneg.mpr vs)]),
        max_eq_left (sub_nonneg.mpr vs)]
      dsimp [d]
      ring
  let j := fun D : Finset ℕ=>∑ i∈P,if D={i} then b i else 0
  let g := fun D : Finset ℕ=>j D+d*a D
  have eval (B : Finset ℕ) (hb : B⊆P) :
      booleanValue g B=B.sum b+d*booleanValue a B := by
    unfold booleanValue
    simp only [g,sum_add_distrib,← mul_sum]
    unfold j
    rw [sum_comm]
    have h (i : ℕ) : (∑ D∈B.powerset,if D={i} then b i else 0)=if i∈B then b i else 0 := by
      by_cases hi : i∈B
      · rw [if_pos hi,sum_eq_single {i}]
        · simp
        · intro D _ ne
          simp [ne]
        · intro hh
          exact (hh (mem_powerset.mpr (singleton_subset_iff.mpr hi))).elim
      · rw [if_neg hi]
        apply sum_eq_zero
        intro D hd
        apply if_neg
        intro e
        rw [e] at hd
        exact hi (singleton_subset_iff.mp (mem_powerset.mp hd))
    simp_rw [h]
    rw [← sum_filter,show P.filter (fun i=>i∈B)=B by ext i; simp; exact fun h=>hb h]
  have gs (D : Finset ℕ) (nz : g D≠0) : D.Nonempty ∧ D⊆P ∧ D.sum x≤1 := by
    by_cases h : a D≠0
    · exact supp D h
    · have jn : j D≠0 := by simpa [g,not_not.mp h] using nz
      obtain ⟨i,hi,ne⟩ := exists_ne_zero_of_sum_ne_zero jn
      have e : D={i} := Classical.byContradiction fun e=>ne (if_neg e)
      rw [e]
      exact ⟨by simp,singleton_subset_iff.mpr hi,by simpa using (xp i hi).2⟩
  have gu (B : Finset ℕ) (hb : B⊆P) : booleanValue g B≤max (s+B.sum w-1) 0 := by
    rw [eval B hb,hinge B hb]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (upper B hb) dp.le) _
  have gl (B : Finset ℕ) (hb : B⊆P) (hc : B.sum x≤1) :
      max (s+B.sum w-2) 0≤booleanValue g B := by
    rw [eval B hb,decomp]
    have h := signed_four_core_lift d (B.sum b) (B.sum v) (booleanValue a B)
      dp.le du (sum_nonneg fun i _=>bn i) (lower B hb hc)
    convert h using 1
    · congr 1
      dsimp [d]
      ring
  refine ⟨g,gs,gu,gl,?_⟩
  intro D hd hc
  exact automatic_certificate_norm g D w s su (fun i hi=>(wp i (hd hi)).2)
    (fun B hb=>⟨gl B (hb.trans hd)
      ((sum_le_sum_of_subset_of_nonneg hb (fun i hi _=>(xp i (hd hi)).1)).trans hc),
      gu B (hb.trans hd)⟩)

/-- Exact probability-law form of the unboxed feasible moment duality.
The two Farkas measures are padded only at the empty face before
normalization, so every required nonempty moment is unchanged. -/
theorem feasible_probability_duality (P : Finset ℕ) (K : Finset (Finset ℕ))
    (sub : K⊆P.powerset) (emp : ∅∈K) (L U : Finset ℕ→ℝ)
    (l0 : L ∅=0) (u0 : U ∅=0) :
    (∃ a : Finset ℕ→ℝ,
      (∀ D,a D≠0 → D∈K ∧ D.Nonempty) ∧
      (∀ B⊆P,booleanValue a B≤U B) ∧
      (∀ B∈K,L B≤booleanValue a B)) ↔
    ∀ μ ν : Finset ℕ→ℝ,
      (∀ B∈K,0≤μ B) → (∀ B∈P.powerset,0≤ν B) →
      (∑ B∈K,μ B)=1 → (∑ B∈P.powerset,ν B)=1 →
      (∀ D∈K,D.Nonempty →
        (∑ B∈K,if D⊆B then μ B else 0)=∑ B∈P.powerset,if D⊆B then ν B else 0) →
      (∑ B∈K,μ B*L B)≤∑ B∈P.powerset,ν B*U B := by
  classical
  let J := K.filter Finset.Nonempty
  let M := fun (B D : Finset ℕ)=>(if D⊆B then (1:ℝ) else 0)
  have eval (a : Finset ℕ→ℝ) (supp : ∀ D,a D≠0 → D∈J) (B : Finset ℕ) :
      booleanValue a B=∑ D∈J,M B D*a D := by
    unfold booleanValue
    simp only [M,ite_mul,one_mul,zero_mul,← sum_filter]
    symm
    apply sum_subset
    · intro D hd
      exact mem_powerset.mpr (mem_filter.mp hd).2
    · intro D hd hn
      by_contra ne
      exact hn (mem_filter.mpr ⟨supp D ne,mem_powerset.mp hd⟩)
  have primal : (∃ a : Finset ℕ→ℝ,
      (∀ D,a D≠0 → D∈K ∧ D.Nonempty) ∧
      (∀ B⊆P,booleanValue a B≤U B) ∧
      (∀ B∈K,L B≤booleanValue a B)) ↔
      (∃ a : Finset ℕ→ℝ,
        (∀ B∈P.powerset,(∑ D∈J,M B D*a D)≤U B) ∧
        (∀ B∈K,L B≤∑ D∈J,M B D*a D)) := by
    constructor
    · rintro ⟨a,s,u,l⟩
      have sp (D : Finset ℕ) (h : a D≠0) : D∈J := mem_filter.mpr (s D h)
      exact ⟨a,fun B hb=>by rw [← eval a sp]; exact u B (mem_powerset.mp hb),
        fun B hb=>by rw [← eval a sp]; exact l B hb⟩
    · rintro ⟨a,u,l⟩
      let b := fun D=>if D∈J then a D else 0
      have sp (D : Finset ℕ) (h : b D≠0) : D∈J :=
        Classical.byContradiction fun e=>h (if_neg e)
      have eq (B : Finset ℕ) : booleanValue b B=∑ D∈J,M B D*a D := by
        rw [eval b sp]
        exact sum_congr rfl fun D hd=>by simp [b,hd]
      exact ⟨b,fun D h=>mem_filter.mp (sp D h),
        fun B hb=>by rw [eq]; exact u B (mem_powerset.mpr hb),
        fun B hb=>by rw [eq]; exact l B hb⟩
  rw [primal,exact_moment_certificate P.powerset K J M L U sub]
  have pad (S : Finset (Finset ℕ)) (e : ∅∈S) (m : Finset ℕ→ℝ) (T : ℝ) (tp : 0<T) :
      let n := fun B=>(m B+(if B=∅ then T-∑ A∈S,m A else 0))/T
      (∑ B∈S,n B)=1 ∧
      (∀ D : Finset ℕ,D.Nonempty →
        (∑ B∈S,if D⊆B then n B else 0)=(∑ B∈S,if D⊆B then m B else 0)/T) ∧
      (∀ f : Finset ℕ→ℝ,f ∅=0 → (∑ B∈S,n B*f B)=(∑ B∈S,m B*f B)/T) := by
    intro n
    have addEmp : (∑ B∈S,if B=∅ then T-∑ A∈S,m A else 0)=T-∑ A∈S,m A := by simp [e]
    constructor
    · dsimp [n]
      simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,addEmp]
      rw [show (∑ B∈S,m B)+(T-∑ A∈S,m A)=T by ring,mul_inv_cancel₀ tp.ne']
    constructor
    · intro D dn
      have h (B : Finset ℕ) : (if D⊆B then n B else 0)=(if D⊆B then m B else 0)/T := by
        by_cases sub : D⊆B
        · have ne : B≠∅ := fun h=>dn.ne_empty (subset_empty.mp (h ▸ sub))
          simp [n,sub,ne]
        · simp [sub]
      exact (sum_congr rfl fun B _=>h B).trans (by simp only [div_eq_mul_inv,← sum_mul])
    · intro f f0
      have h (B : Finset ℕ) : n B*f B=(m B*f B)/T := by
        by_cases e : B=∅ <;> simp [n,e,f0,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
      exact (sum_congr rfl fun B _=>h B).trans (by simp [div_eq_mul_inv,← sum_mul])
  constructor
  · intro h μ ν mp np mt nt mom
    apply h μ ν mp np
    intro D hd
    simpa [M,mul_ite,mul_one,mul_zero] using mom D (mem_filter.mp hd).1 (mem_filter.mp hd).2
  · intro h μ ν mp np mom
    let A := ∑ B∈K,μ B
    let B := ∑ B∈P.powerset,ν B
    let T := 1+A+B
    have ap : 0≤A := sum_nonneg mp
    have bp : 0≤B := sum_nonneg np
    have tp : 0<T := by dsimp [T]; linarith
    let m := fun X=>(μ X+(if X=∅ then T-A else 0))/T
    let n := fun X=>(ν X+(if X=∅ then T-B else 0))/T
    have mn (X : Finset ℕ) (hx : X∈K) : 0≤m X := by
      apply div_nonneg _ tp.le
      apply add_nonneg (mp X hx)
      split
      · dsimp [T]; linarith
      · exact le_rfl
    have nn (X : Finset ℕ) (hx : X∈P.powerset) : 0≤n X := by
      apply div_nonneg _ tp.le
      apply add_nonneg (np X hx)
      split
      · dsimp [T]; linarith
      · exact le_rfl
    obtain ⟨mt,mm,ml⟩ := pad K emp μ T tp
    obtain ⟨nt,nm,nu⟩ := pad P.powerset (mem_powerset.mpr (empty_subset P)) ν T tp
    have eq (D : Finset ℕ) (hd : D∈K) (dn : D.Nonempty) :
        (∑ X∈K,if D⊆X then m X else 0)=∑ X∈P.powerset,if D⊆X then n X else 0 := by
      change (∑ X∈K,if D⊆X then m X else 0)=_
      rw [show (∑ X∈K,if D⊆X then m X else 0)=(∑ X∈K,if D⊆X then μ X else 0)/T from mm D dn,
        show (∑ X∈P.powerset,if D⊆X then n X else 0)=(∑ X∈P.powerset,if D⊆X then ν X else 0)/T from nm D dn]
      congr 1
      simpa [M,mul_ite,mul_one,mul_zero] using mom D (mem_filter.mpr ⟨hd,dn⟩)
    have e := h m n mn nn mt nt eq
    rw [show (∑ X∈K,m X*L X)=(∑ X∈K,μ X*L X)/T from ml L l0,
      show (∑ X∈P.powerset,n X*U X)=(∑ X∈P.powerset,ν X*U X)/T from nu U u0] at e
    exact (div_le_div_iff_of_pos_right tp).mp e

end
end Erdos708
