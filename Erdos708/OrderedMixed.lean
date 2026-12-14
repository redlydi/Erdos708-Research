import Erdos708.OrderedParity

namespace Erdos708
open Finset
noncomputable section

private theorem mixed_project (a : Finset ℕ → ℝ) (U B : Finset ℕ)
    (supp : ∀ D,a D≠0 → D⊆U) :
    booleanValue a B=booleanValue a (B∩U) := by
  unfold booleanValue
  symm
  apply sum_subset
  · intro D hd
    exact mem_powerset.mpr ((mem_powerset.mp hd).trans inter_subset_left)
  · intro D hd hn
    by_contra ne
    exact hn (mem_powerset.mpr (subset_inter (mem_powerset.mp hd) (supp D ne)))

private theorem mixed_singletons (U B : Finset ℕ) :
    booleanValue (fun D=>∑ i∈U,if D={i} then (1:ℝ) else 0) B=((B∩U).card:ℝ) := by
  classical
  unfold booleanValue
  rw [sum_comm]
  have h (i : ℕ) : (∑ D∈B.powerset,if D={i} then (1:ℝ) else 0)=if i∈B then 1 else 0 := by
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
  rw [← sum_filter]
  have eq : U.filter (fun i=>i∈B)=B∩U := by ext i; simp [and_comm]
  simp [eq]

private theorem mixed_root_eval (U B : Finset ℕ) (q : ℕ) (w : ℝ)
    (b : Finset ℕ → ℝ) (hq : q∉U) (supp : ∀ D,b D≠0 → D⊆U) :
    booleanValue (fun D=>if q∈D then w*b (D.erase q) else 0) B =
      if q∈B then w*booleanValue b (B∩U) else 0 := by
  classical
  by_cases h : q∈B
  · rw [if_pos h]
    have e : insert q (B.erase q)=B := insert_erase h
    have ee : (B.erase q)∩U=B∩U := by
      ext i
      simp only [mem_inter,mem_erase]
      constructor
      · exact fun z=>⟨z.1.2,z.2⟩
      · intro z
        exact ⟨⟨fun he=>hq (he ▸ z.2),z.1⟩,z.2⟩
    conv_lhs => rw [← e]
    unfold booleanValue
    rw [sum_powerset_insert (not_mem_erase _ _)]
    have z : (∑ D∈(B.erase q).powerset,if q∈D then w*b (D.erase q) else 0)=0 := by
      apply sum_eq_zero
      intro D hd
      exact if_neg fun he=>not_mem_erase q B (mem_powerset.mp hd he)
    have r : (∑ D∈(B.erase q).powerset,
        if q∈insert q D then w*b ((insert q D).erase q) else 0)=
        w*∑ D∈(B.erase q).powerset,b D := by
      rw [mul_sum]
      apply sum_congr rfl
      intro D hd
      have ne : q∉D := fun h=>not_mem_erase q B (mem_powerset.mp hd h)
      simp [ne]
    rw [z,r,zero_add]
    change w*booleanValue b (B.erase q)=w*booleanValue b (B∩U)
    rw [mixed_project b U (B.erase q) supp,ee]
  · rw [if_neg h]
    apply sum_eq_zero
    intro D hd
    exact if_neg fun e=>h (mem_powerset.mp hd e)

/-- The mixed-price polynomial (P) and its signed deficit (D), without
a fractional-mass restriction or a rank bound. The cost order is used
only to construct the two ordered union polynomials. -/
theorem ordered_mixed_certificate (U F : Finset ℕ) (x w : ℕ → ℝ)
    (dis : Disjoint U F)
    (xp : ∀ i∈U∪F,0≤x i ∧ x i≤1)
    (ord : ∀ i∈U,∀ j∈U,i≤j → x i≤x j)
    (wp : ∀ i∈F,0≤w i ∧ w i≤1) :
    ∃ g : Finset ℕ → ℝ,
      (∀ D,g D≠0 → D.Nonempty ∧ D⊆U∪F ∧ D.sum x≤1) ∧
      (∀ D,|g D|≤1) ∧
      (∀ B,booleanValue g B≤max (((B∩U).card:ℝ)+(B∩F).sum w-1) 0) ∧
      (∀ B⊆U∪F,B.sum x≤1 →
        let N := (B∩U).card
        let V := (B∩F).sum w
        0≤booleanValue g B ∧
          max ((N:ℝ)+V-2) 0-booleanValue g B≤
            if N=0 then max (V-2) 0 else if (-1:ℝ)^N= -1 then max (V-1) 0 else 0) := by
  classical
  have xu : ∀ i∈U,0≤x i := fun i hi=>(xp i (mem_union_left _ hi)).1
  obtain ⟨a,asup,an,au,al⟩ :=
    (ordered_stopping_parity U x 1 zero_le_one xu ord).1
      (fun i hi=>(xp i (mem_union_left _ hi)).2)
  have each (q : ℕ) : ∃ b : Finset ℕ → ℝ, q∈F →
      (∀ D,b D≠0 → D.Nonempty ∧ D⊆U ∧ D.sum x≤1-x q) ∧
      (∀ D,|b D|≤1) ∧
      (∀ B⊆U,booleanValue b B≤(if B=∅ then 0 else 1)) ∧
      (∀ B⊆U,B.sum x≤1-x q → 0≤booleanValue b B ∧
        (B.Nonempty → (-1:ℝ)^B.card=1 → booleanValue b B=1)) := by
    by_cases h : q∈F
    · obtain ⟨b,s,n,u,l⟩ := (ordered_stopping_parity U x (1-x q)
        (sub_nonneg.mpr (xp q (mem_union_right _ h)).2) xu ord).2
      exact ⟨b,fun _=>⟨s,n,u,l⟩⟩
    · exact ⟨fun _=>0,fun hq=>(h hq).elim⟩
  choose b hb using each
  let f := fun (q : ℕ) (D : Finset ℕ) => if q∈D then w q*b q (D.erase q) else 0
  let j := fun D : Finset ℕ => ∑ i∈U,if D={i} then (1:ℝ) else 0
  let g := fun D : Finset ℕ => j D-a D+∑ q∈F,f q D
  have fsup (q : ℕ) (hq : q∈F) (D : Finset ℕ) (nz : f q D≠0) :
      q∈D ∧ (D.erase q).Nonempty ∧ D.erase q⊆U ∧ (D.erase q).sum x≤1-x q := by
    have qd : q∈D := by by_contra h; exact nz (if_neg h)
    have bn : b q (D.erase q)≠0 := by intro e; exact nz (by simp [f,qd,e])
    exact ⟨qd,(hb q hq).1 _ bn⟩
  have jval (D : Finset ℕ) : j D=if D.card=1 ∧ D⊆U then 1 else 0 := by
    by_cases h : D.card=1 ∧ D⊆U
    · obtain ⟨i,hi⟩ := card_eq_one.mp h.1
      have iu := h.2 (show i∈D by simp [hi])
      rw [if_pos h]
      unfold j
      rw [sum_eq_single i]
      · simp [hi]
      · intro q _ ne
        simp [hi,Ne.symm ne]
      · exact fun e=>(e iu).elim
    · rw [if_neg h]
      apply sum_eq_zero
      intro i hi
      apply if_neg
      intro e
      apply h
      rw [e]
      exact ⟨card_singleton _,singleton_subset_iff.mpr hi⟩
  have jsub (D : Finset ℕ) (h : j D≠0) : D.card=1 ∧ D⊆U := by
    by_contra e
    exact h (by simp [jval,e])
  have rootZero (q : ℕ) (hq : q∈F) (D : Finset ℕ) (sub : D⊆U) : f q D=0 :=
    if_neg fun h=>disjoint_left.mp dis (sub h) hq
  have eval (B : Finset ℕ) :
      booleanValue g B=((B∩U).card:ℝ)-booleanValue a (B∩U)+
        ∑ q∈B∩F,w q*booleanValue (b q) (B∩U) := by
    unfold booleanValue
    simp only [g,sum_add_distrib,sum_sub_distrib]
    rw [sum_comm (s:=B.powerset) (t:=F)]
    change booleanValue j B-booleanValue a B+
      (∑ q∈F,booleanValue (f q) B)=_
    rw [mixed_singletons U B,mixed_project a U B (fun D h=>(asup D h).2.1)]
    have e (q : ℕ) (hq : q∈F) : booleanValue (f q) B=
        if q∈B then w q*booleanValue (b q) (B∩U) else 0 :=
      mixed_root_eval U B q (w q) (b q) (fun h=>disjoint_left.mp dis h hq)
        (fun D h=>((hb q hq).1 D h).2.1)
    rw [sum_congr rfl e,← sum_filter]
    congr 2
    ext i
    simp [and_comm]
  refine ⟨g,?_,?_,?_,?_⟩
  · intro D nz
    by_cases u : D⊆U
    · have z := sum_eq_zero (fun q hq=>rootZero q hq D u)
      have h : j D≠0 ∨ a D≠0 := by
        by_contra! e
        exact nz (by simp [g,e.1,e.2,z])
      rcases h with h|h
      · obtain ⟨i,e⟩ := card_eq_one.mp (jsub D h).1
        rw [e]
        exact ⟨by simp,singleton_subset_iff.mpr (mem_union_left _ (u (by simp [e]))),
          by simpa using (xp i (mem_union_left _ (u (by simp [e])))).2⟩
      · exact ⟨(asup D h).1,u.trans subset_union_left,(asup D h).2.2⟩
    · have jz : j D=0 := Classical.byContradiction (fun h=>u (jsub D h).2)
      have az : a D=0 := Classical.byContradiction (fun h=>u (asup D h).2.1)
      have nz' : (∑ q∈F,f q D)≠0 := by simpa [g,jz,az] using nz
      obtain ⟨q,hq,ne⟩ := exists_ne_zero_of_sum_ne_zero nz'
      obtain ⟨qd,dn,ds,dc⟩ := fsup q hq D ne
      rw [← insert_erase qd,sum_insert (not_mem_erase _ _)]
      exact ⟨by simp,insert_subset (mem_union_right _ hq) (ds.trans subset_union_left),by linarith⟩
  · intro D
    by_cases u : D⊆U
    · have z := sum_eq_zero (fun q hq=>rootZero q hq D u)
      by_cases h : D.card=1
      · have cost : D.sum x≤1 := by
          obtain ⟨i,e⟩ := card_eq_one.mp h
          simpa [e] using (xp i (mem_union_left _ (u (by simp [e])))).2
        have value := (al D u cost).2 (by norm_num [h])
        have a0 : a ∅=0 := by by_contra e; exact (asup ∅ e).1.ne_empty rfl
        obtain ⟨i,e⟩ := card_eq_one.mp h
        have ae : a D=1 := by
          rw [e] at value ⊢
          change booleanValue a (insert i ∅)=1 at value
          unfold booleanValue at value
          rw [sum_powerset_insert (not_mem_empty i)] at value
          simpa [a0] using value
        simp [g,jval,u,h,ae,z]
      · simpa [g,jval,h,z] using an D
    · have jz : j D=0 := Classical.byContradiction (fun h=>u (jsub D h).2)
      have az : a D=0 := Classical.byContradiction (fun h=>u (asup D h).2.1)
      by_cases nz : (∑ q∈F,f q D)=0
      · simp [g,jz,az,nz]
      · obtain ⟨q,hq,ne⟩ := exists_ne_zero_of_sum_ne_zero nz
        obtain ⟨qd,dn,ds,dc⟩ := fsup q hq D ne
        have eq : (∑ i∈F,f i D)=f q D := by
          apply sum_eq_single q
          · intro i hi iq
            exact Classical.byContradiction (fun hn=>
              disjoint_left.mp dis (ds (mem_erase.mpr ⟨iq,(fsup i hi D hn).1⟩)) hi)
          · exact fun h=>(h hq).elim
        rw [show g D=f q D by simp [g,jz,az,eq],show f q D=w q*b q (D.erase q) from if_pos qd,abs_mul,abs_of_nonneg (wp q hq).1]
        exact (mul_le_mul (wp q hq).2 ((hb q hq).2.1 _) (abs_nonneg _) zero_le_one).trans (by norm_num)
  · intro B
    rw [eval]
    let E := B∩U
    let V := B∩F
    have upper := au E inter_subset_right
    have r (q : ℕ) (hq : q∈V) : w q*booleanValue (b q) E≤w q*(if E=∅ then 0 else 1) :=
      mul_le_mul_of_nonneg_left ((hb q (mem_inter.mp hq).2).2.2.1 E inter_subset_right)
        (wp q (mem_inter.mp hq).2).1
    have z := sum_le_sum r
    rw [← sum_mul] at z
    change (E.card:ℝ)-booleanValue a E+∑ q∈V,w q*booleanValue (b q) E≤
      max ((E.card:ℝ)+V.sum w-1) 0
    by_cases e : E=∅
    · have a0 : a ∅=0 := Classical.byContradiction (fun h=>(asup ∅ h).1.ne_empty rfl)
      have az : booleanValue a E=0 := by rw [e]; simp [booleanValue,a0]
      have cz : E.card=0 := by rw [e]; simp
      rw [if_pos e,mul_zero] at z
      rw [cz,Nat.cast_zero,az,sub_self,zero_add]
      exact z.trans (le_max_right _ _)
    · simp [e] at upper z
      exact (show _≤(E.card:ℝ)+V.sum w-1 by linarith only [upper,z]).trans (le_max_left _ _)
  · intro B hbB budget
    dsimp only
    rw [eval]
    let E := B∩U
    let V := B∩F
    have er : E⊆U := inter_subset_right
    have ec : E.sum x≤1 :=
      (sum_le_sum_of_subset_of_nonneg inter_subset_left
        (fun i hi _=>(xp i (hbB hi)).1)).trans budget
    have cost (q : ℕ) (hq : q∈V) : E.sum x≤1-x q := by
      have qn : q∉E := fun h=>disjoint_left.mp dis (mem_inter.mp h).2 (mem_inter.mp hq).2
      have sub : insert q E⊆B := insert_subset (mem_inter.mp hq).1 inter_subset_left
      have h := (sum_le_sum_of_subset_of_nonneg sub
        (fun i hi _=>(xp i (hbB hi)).1)).trans budget
      rw [sum_insert qn] at h
      linarith
    obtain ⟨le,odd⟩ := al E er ec
    have vl : 0≤V.sum w := sum_nonneg fun q hq=>(wp q (mem_inter.mp hq).2).1
    have rn : 0≤∑ q∈V,w q*booleanValue (b q) E :=
      sum_nonneg fun q hq=>mul_nonneg (wp q (mem_inter.mp hq).2).1
        ((hb q (mem_inter.mp hq).2).2.2.2 E er (cost q hq)).1
    change 0≤(E.card:ℝ)-booleanValue a E+∑ q∈V,w q*booleanValue (b q) E ∧
      max ((E.card:ℝ)+V.sum w-2) 0-
        ((E.card:ℝ)-booleanValue a E+∑ q∈V,w q*booleanValue (b q) E)≤
        (if E.card=0 then max (V.sum w-2) 0 else if (-1:ℝ)^E.card= -1 then max (V.sum w-1) 0 else 0)
    by_cases e : E=∅
    · have a0 : a ∅=0 := Classical.byContradiction (fun h=>(asup ∅ h).1.ne_empty rfl)
      have bz (q : ℕ) (hq : q∈V) : b q ∅=0 := by
        exact Classical.byContradiction (fun h=>((hb q (mem_inter.mp hq).2).1 ∅ h).1.ne_empty rfl)
      have zz : (∑ q∈V,w q*booleanValue (b q) E)=0 := by
        apply sum_eq_zero
        intro q hq
        simp [e,booleanValue,bz q hq]
      rw [zz,e]
      simp [booleanValue,a0]
    · have n0 : E.card≠0 := fun h=>e (card_eq_zero.mp h)
      have n1 : (1:ℝ)≤E.card := by exact_mod_cast (show 1≤E.card by omega)
      have signs : (-1:ℝ)^E.card=1 ∨ (-1:ℝ)^E.card= -1 := by
        induction E.card with
        | zero => simp
        | succ n ih => rw [pow_succ]; rcases ih with h|h <;> simp [h]
      rcases signs with even|od
      · have n2 : (2:ℝ)≤E.card := by
          have ne : E.card≠1 := by intro h; norm_num [h] at even
          exact_mod_cast (show 2≤E.card by omega)
        have eq : (∑ q∈V,w q*booleanValue (b q) E)=V.sum w := by
          apply sum_congr rfl
          intro q hq
          rw [((hb q (mem_inter.mp hq).2).2.2.2 E er (cost q hq)).2
            (nonempty_iff_ne_empty.mpr e) even,mul_one]
        simp [e] at le
        rw [eq]
        rw [if_neg n0,if_neg (by rw [even]; norm_num)]
        constructor
        · linarith
        · apply sub_nonpos.mpr
          exact max_le (by linarith) (by linarith)
      · rw [odd od]
        rw [if_neg n0,if_pos od]
        constructor
        · linarith
        · have h : max ((E.card:ℝ)+V.sum w-2) 0 ≤
              (E.card:ℝ)-1+max (V.sum w-1) 0 :=
            max_le (by linarith [le_max_left (V.sum w-1) (0:ℝ)])
              (by linarith [le_max_right (V.sum w-1) (0:ℝ)])
          linarith only [h,rn]

/-- The original unrestricted-rank finite mixed certificate under (FM).
Binary prices are the special case F empty. -/
theorem ordered_fractional_mass_certificate (U F : Finset ℕ) (x w : ℕ → ℝ)
    (dis : Disjoint U F)
    (xp : ∀ i∈U∪F,0≤x i ∧ x i≤1)
    (ord : ∀ i∈U,∀ j∈U,i≤j → x i≤x j)
    (wp : ∀ i∈F,0≤w i ∧ w i≤1)
    (fm : ∀ B⊆U∪F,B.sum x≤1 → (B∩F).sum w≤1) :
    ∃ g : Finset ℕ → ℝ,
      (∀ D,g D≠0 → D.Nonempty ∧ D⊆U∪F ∧ D.sum x≤1) ∧
      (∀ D,|g D|≤1) ∧
      (∀ B,booleanValue g B≤max (((B∩U).card:ℝ)+(B∩F).sum w-1) 0) ∧
      (∀ B⊆U∪F,B.sum x≤1 →
        max (((B∩U).card:ℝ)+(B∩F).sum w-2) 0≤booleanValue g B) := by
  obtain ⟨g,s,n,u,l⟩ := ordered_mixed_certificate U F x w dis xp ord wp
  refine ⟨g,s,n,u,?_⟩
  intro B hb hc
  have h := fm B hb hc
  obtain ⟨_,le⟩ := l B hb hc
  have a : max ((B∩F).sum w-2) 0=0 := max_eq_right (by linarith)
  have b : max ((B∩F).sum w-1) 0=0 := max_eq_right (by linarith)
  rw [a,b] at le
  split_ifs at le <;> linarith

end
end Erdos708
