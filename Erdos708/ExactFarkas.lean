import Erdos708.MomentDuality

namespace Erdos708
open Finset
noncomputable section

theorem finite_unboxed_farkas {ι : Type*} (J : Finset ι)
    (R : Finset ((ι → ℝ) × ℝ)) :
    (∃ x : ι → ℝ, ∀ r ∈ R, (∑ i ∈ J, r.1 i*x i) ≤ r.2) ↔
      ∀ c : ((ι → ℝ) × ℝ) → ℝ, (∀ r ∈ R, 0 ≤ c r) →
        (∀ i ∈ J, (∑ r ∈ R, c r*r.1 i) = 0) →
        0 ≤ ∑ r ∈ R, c r*r.2 := by
  classical
  constructor
  · rintro ⟨x,hx⟩ c cp cz
    have h := sum_le_sum (fun r (hr : r ∈ R) =>
      mul_le_mul_of_nonneg_left (hx r hr) (cp r hr))
    simp only [mul_sum,← mul_assoc] at h
    rw [sum_comm] at h
    have z : (∑ i ∈ J, ∑ r ∈ R, c r*r.1 i*x i)=0 := by
      apply sum_eq_zero
      intro i hi
      rw [← sum_mul,cz i hi,zero_mul]
    rwa [z] at h
  induction J using Finset.induction_on generalizing R with
  | empty =>
    intro h
    refine ⟨0,?_⟩
    intro r hr
    have z := h (fun t => if t=r then 1 else 0)
      (fun t _ => by dsimp; split <;> norm_num) (by simp)
    simpa [ite_mul,hr] using z
  | @insert k J nk ih =>
    intro dual
    let Z := R.filter (fun r => r.1 k=0)
    let P := R.filter (fun r => 0 < r.1 k)
    let N := R.filter (fun r => r.1 k < 0)
    let comb := fun (p n : (ι → ℝ) × ℝ) =>
      (fun i => (-n.1 k)*p.1 i+p.1 k*n.1 i, (-n.1 k)*p.2+p.1 k*n.2)
    let T := Z ∪ ((P.product N).image (fun pn => comb pn.1 pn.2))
    have witness (t : (ι → ℝ) × ℝ) (ht : t ∈ T) :
        ∃ c : ((ι → ℝ) × ℝ) → ℝ, (∀ r ∈ R, 0 ≤ c r) ∧
          (∀ i, (∑ r ∈ R, c r*r.1 i) = t.1 i) ∧
          (∑ r ∈ R, c r*r.2) = t.2 ∧ t.1 k=0 := by
      rcases mem_union.mp ht with hz|hp
      · obtain ⟨hr,hk⟩ := mem_filter.mp hz
        refine ⟨fun r => if r=t then 1 else 0,?_,?_,?_,hk⟩
        · intro r _
          dsimp
          split <;> norm_num
        · intro i
          simp [ite_mul,hr]
        · simp [ite_mul,hr]
      · obtain ⟨⟨p,n⟩,hp,he⟩ := mem_image.mp hp
        obtain ⟨hP,hN⟩ := mem_product.mp hp
        obtain ⟨pr,pk⟩ := mem_filter.mp hP
        obtain ⟨nr,nk'⟩ := mem_filter.mp hN
        subst t
        refine ⟨fun r => (if r=p then -n.1 k else 0)+(if r=n then p.1 k else 0),?_,?_,?_,?_⟩
        · intro r _
          apply add_nonneg <;> split <;> linarith
        · intro i
          simp [comb,add_mul,sum_add_distrib,ite_mul,pr,nr]
        · simp [comb,add_mul,sum_add_distrib,ite_mul,pr,nr]
        · dsimp [comb]; ring
    let g := fun t => if h : t ∈ T then Classical.choose (witness t h) else 0
    have spec (t : (ι → ℝ) × ℝ) (ht : t ∈ T) :
        (∀ r ∈ R, 0 ≤ g t r) ∧ (∀ i, (∑ r ∈ R, g t r*r.1 i)=t.1 i) ∧
        (∑ r ∈ R, g t r*r.2)=t.2 ∧ t.1 k=0 := by
      simpa only [g,dif_pos ht] using Classical.choose_spec (witness t ht)
    have dualT (c : ((ι → ℝ) × ℝ) → ℝ) (cp : ∀ t ∈ T, 0 ≤ c t)
        (cz : ∀ i ∈ J, (∑ t ∈ T, c t*t.1 i)=0) :
        0 ≤ ∑ t ∈ T, c t*t.2 := by
      let b := fun r => ∑ t ∈ T, c t*g t r
      have bp (r : (ι → ℝ) × ℝ) (hr : r ∈ R) : 0 ≤ b r :=
        sum_nonneg fun t ht => mul_nonneg (cp t ht) ((spec t ht).1 r hr)
      have eq (i : ι) : (∑ r ∈ R, b r*r.1 i) = ∑ t ∈ T, c t*t.1 i := by
        simp only [b,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro t ht
        simp_rw [mul_assoc,← mul_sum,(spec t ht).2.1 i]
      have rhs : (∑ r ∈ R, b r*r.2) = ∑ t ∈ T, c t*t.2 := by
        simp only [b,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro t ht
        simp_rw [mul_assoc,← mul_sum,(spec t ht).2.2.1]
      rw [← rhs]
      apply dual b bp
      intro i hi
      rw [eq]
      rcases mem_insert.mp hi with e|e
      · subst i
        exact sum_eq_zero fun t ht => by rw [(spec t ht).2.2.2,mul_zero]
      · exact cz i e
    obtain ⟨x,hx⟩ := ih T dualT
    let a := fun r : (ι → ℝ) × ℝ => (r.2-∑ i ∈ J, r.1 i*x i)/r.1 k
    have bounds (p : (ι → ℝ) × ℝ) (hp : p ∈ P) (n : (ι → ℝ) × ℝ) (hn : n ∈ N) :
        a n ≤ a p := by
      have pp := (mem_filter.mp hp).2
      have np := (mem_filter.mp hn).2
      have c := hx (comb p n) (mem_union_right _ (mem_image.mpr ⟨(p,n),mem_product.mpr ⟨hp,hn⟩,rfl⟩))
      dsimp [comb] at c
      simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum] at c
      dsimp [a]
      apply (le_div_iff₀ pp).mpr
      rw [div_mul_eq_mul_div]
      apply (div_le_iff_of_neg np).mpr
      nlinarith only [c]
    have chooseK : ∃ z : ℝ, (∀ n ∈ N, a n ≤ z) ∧ (∀ p ∈ P, z ≤ a p) := by
      by_cases hn : N.Nonempty
      · obtain ⟨n,hn,hmax⟩ := N.exists_max_image a hn
        exact ⟨a n,hmax,fun p hp => bounds p hp n hn⟩
      · by_cases hp : P.Nonempty
        · obtain ⟨p,hp,hmin⟩ := P.exists_min_image a hp
          exact ⟨a p,fun n hn' => False.elim (hn ⟨n,hn'⟩),hmin⟩
        · exact ⟨0,fun n hn' => False.elim (hn ⟨n,hn'⟩),
            fun p hp' => False.elim (hp ⟨p,hp'⟩)⟩
    obtain ⟨z,zl,zu⟩ := chooseK
    refine ⟨fun i => if i=k then z else x i,?_⟩
    intro r hr
    rw [sum_insert nk]
    have eq : (∑ i ∈ J, r.1 i*(if i=k then z else x i)) =
        ∑ i ∈ J, r.1 i*x i := by
      apply sum_congr rfl
      intro i hi
      have ne : i ≠ k := fun h => nk (by simpa [h] using hi)
      simp only [if_neg ne]
    rw [eq]
    simp only [if_pos rfl,if_true]
    rcases lt_trichotomy (r.1 k) 0 with h|h|h
    · have e := (div_le_iff_of_neg h).mp (zl r (mem_filter.mpr ⟨hr,h⟩))
      rw [mul_comm (r.1 k) z]
      exact le_sub_iff_add_le.mp e
    · have e := hx r (mem_union_left _ (mem_filter.mpr ⟨hr,h⟩))
      rw [h,zero_mul,zero_add]
      exact e
    · have e := (le_div_iff₀ h).mp (zu r (mem_filter.mpr ⟨hr,h⟩))
      rw [mul_comm (r.1 k) z]
      exact le_sub_iff_add_le.mp e

theorem indexed_unboxed_farkas {ι ρ : Type*} (J : Finset ι) (R : Finset ρ)
    (A : ρ → ι → ℝ) (b : ρ → ℝ) :
    (∃ x : ι → ℝ, ∀ r ∈ R, (∑ i ∈ J, A r i*x i) ≤ b r) ↔
      ∀ c : ρ → ℝ, (∀ r ∈ R, 0 ≤ c r) →
        (∀ i ∈ J, (∑ r ∈ R, c r*A r i)=0) → 0 ≤ ∑ r ∈ R, c r*b r := by
  classical
  constructor
  · rintro ⟨x,hx⟩ c cp cz
    have h := sum_le_sum (fun r (hr : r ∈ R) => mul_le_mul_of_nonneg_left (hx r hr) (cp r hr))
    simp only [mul_sum,← mul_assoc] at h
    rw [sum_comm] at h
    have z : (∑ i ∈ J, ∑ r ∈ R, c r*A r i*x i)=0 := by
      apply sum_eq_zero
      intro i hi
      rw [← sum_mul,cz i hi,zero_mul]
    rwa [z] at h
  intro dual
  let f := fun r => (A r,b r)
  let T := R.image f
  have pre (t : (ι → ℝ) × ℝ) (ht : t ∈ T) : ∃ r ∈ R, f r=t := mem_image.mp ht
  by_cases hr : R.Nonempty
  · let g := fun t => if h : t ∈ T then Classical.choose (pre t h) else hr.choose
    have spec (t : (ι → ℝ) × ℝ) (ht : t ∈ T) : g t ∈ R ∧ f (g t)=t := by
      simpa only [g,dif_pos ht] using Classical.choose_spec (pre t ht)
    have inj : Set.InjOn g ↑T := by
      intro t ht u hu eq
      exact ((spec t ht).2.symm.trans (congrArg f eq)).trans (spec u hu).2
    have sub : T.image g ⊆ R := by
      intro r h
      obtain ⟨t,ht,rfl⟩ := mem_image.mp h
      exact (spec t ht).1
    have dualT (c : ((ι → ℝ) × ℝ) → ℝ) (cp : ∀ t ∈ T, 0 ≤ c t)
        (cz : ∀ i ∈ J, (∑ t ∈ T, c t*t.1 i)=0) : 0 ≤ ∑ t ∈ T, c t*t.2 := by
      let d := fun r => if r ∈ T.image g then c (f r) else 0
      have dp (r : ρ) (_ : r ∈ R) : 0 ≤ d r := by
        dsimp [d]
        split
        · rename_i h
          obtain ⟨t,ht,rfl⟩ := mem_image.mp h
          rw [(spec t ht).2]
          exact cp t ht
        · exact le_rfl
      have eq (v : ((ι → ℝ) × ℝ) → ℝ) :
          (∑ r ∈ R, d r*v (f r)) = ∑ t ∈ T, c t*v t := by
        calc
          _ = ∑ r ∈ T.image g, d r*v (f r) := by
            symm
            apply sum_subset sub
            intro r _ h
            dsimp only [d]
            rw [if_neg h,zero_mul]
          _ = ∑ t ∈ T, d (g t)*v (f (g t)) := by rw [sum_image inj]
          _ = _ := by
            apply sum_congr rfl
            intro t ht
            have h : g t ∈ T.image g := mem_image.mpr ⟨t,ht,rfl⟩
            simp only [d,if_pos h,(spec t ht).2]
      have h := dual d dp (fun i hi => by simpa [f] using (eq (fun t => t.1 i)).trans (cz i hi))
      exact (eq (fun t => t.2)) ▸ h
    obtain ⟨x,hx⟩ := (finite_unboxed_farkas J T).mpr dualT
    exact ⟨x,fun r h => hx (f r) (mem_image.mpr ⟨r,h,rfl⟩)⟩
  · exact ⟨0,fun r h => False.elim (hr ⟨r,h⟩)⟩

end
end Erdos708
