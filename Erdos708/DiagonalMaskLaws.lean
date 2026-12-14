import Erdos708.IndependentCoverage
import Mathlib.Data.Finset.Powerset

namespace Erdos708
open Finset
noncomputable section

private theorem diagonal_containing_count (P D : Finset ℕ) (k : ℕ)
    (ds : D⊆P) (dk : D.card≤k) :
    ((P.powersetCard k).filter (fun B=>D⊆B)).card =
      (P.card-D.card).choose (k-D.card) := by
  classical
  let T := (P\D).powersetCard (k-D.card)
  let S := (P.powersetCard k).filter (fun B=>D⊆B)
  have im : T.image (fun B=>B∪D)=S := by
    ext B
    constructor
    · intro h
      obtain ⟨A,hA,e⟩ := mem_image.mp h
      obtain ⟨as,ac⟩ := mem_powersetCard.mp hA
      have dis : Disjoint A D := disjoint_left.mpr fun x hx hd=>(mem_sdiff.mp (as hx)).2 hd
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
      · rw [← e]
        exact union_subset (as.trans sdiff_subset) ds
      · rw [← e,card_union_of_disjoint dis,ac]
        omega
      · rw [← e]
        exact subset_union_right
    · intro h
      obtain ⟨hb,db⟩ := mem_filter.mp h
      obtain ⟨bp,bc⟩ := mem_powersetCard.mp hb
      refine mem_image.mpr ⟨B\D,mem_powersetCard.mpr ⟨?_,?_⟩,sdiff_union_of_subset db⟩
      · intro x hx
        exact mem_sdiff.mpr ⟨bp (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
      · rw [card_sdiff db,bc]
  have inj : Set.InjOn (fun B : Finset ℕ=>B∪D) (↑T : Set (Finset ℕ)) := by
    intro A ha B hb e
    change A∪D=B∪D at e
    have as := (mem_powersetCard.mp (show A∈T from ha)).1
    have bs := (mem_powersetCard.mp (show B∈T from hb)).1
    ext x
    constructor
    · intro hx
      have hx' : x∈A∪D := mem_union_left _ hx
      rw [e] at hx'
      exact (mem_union.mp hx').resolve_right (mem_sdiff.mp (as hx)).2
    · intro hx
      have hx' : x∈B∪D := mem_union_left _ hx
      rw [← e] at hx'
      exact (mem_union.mp hx').resolve_right (mem_sdiff.mp (bs hx)).2
  change S.card=_
  rw [← im,card_image_of_injOn inj]
  simp only [T,card_powersetCard,card_sdiff ds]

private theorem diagonal_pair_count (n : ℕ) (hn : 3≤n) :
    (n.choose 2:ℝ)*2=(n:ℝ)*((n:ℝ)-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  have e := Nat.succ_mul_choose_eq (j+2) 1
  rw [Nat.choose_one_right] at e
  have e' : ((j+2+1:ℕ):ℝ)*((j+2:ℕ):ℝ)=((j+2+1:ℕ).choose 2:ℝ)*2 := by
    exact_mod_cast e
  have x : (3+j:ℕ)=j+2+1 := by omega
  rw [x]
  push_cast at e' ⊢
  linarith

/-- General diagonal obstruction, using the actual laws on masks
insert f B where B ranges over the unit-label subsets. The fractional
label is present in every support mask. Every feasible moment,
including those involving f, is matched. -/
theorem diagonal_general_mask_laws (P : Finset ℕ) (f : ℕ) (hf : f∉P)
    (hm : 3≤P.card) (v : ℝ) (vp : 0<v) (vu : v<1) :
    let m := (P.card:ℝ)
    let a := 2/(m*(m-1))
    let b := 2-m*a
    ∃ μ ν : Finset ℕ→ℝ,
      (∀ B∈P.powerset,0≤μ B ∧ 0≤ν B) ∧
      (∀ B∈P.powerset,μ B≠0 → (6:ℝ)/17*B.card+4/17≤1) ∧
      (∑ B∈P.powerset,μ B)=a+b ∧
      (∑ B∈P.powerset,ν B)=a+b ∧
      (∀ D⊆insert f P,
        (6:ℝ)/17*(D.erase f).card+(if f∈D then 4/17 else 0)≤1 →
        (∑ B∈P.powerset,if D⊆insert f B then μ B else 0)=
          ∑ B∈P.powerset,if D⊆insert f B then ν B else 0) ∧
      (∑ B∈P.powerset,μ B*max ((B.card:ℝ)+v-2) 0)=v ∧
      (∑ B∈P.powerset,ν B*max ((B.card:ℝ)+v-1) 0)=2*v+2*(1-v)/m ∧
      (∑ B∈P.powerset,μ B*max ((B.card:ℝ)+v-1) 0)=1+v := by
  classical
  intro m a b
  have hmR : 3≤m := by change (3:ℝ)≤(P.card:ℝ); exact_mod_cast hm
  have mp : 0<m := by linarith
  have m1 : 0<m-1 := by linarith
  have masses := diagonal_general_masses m hmR
  obtain ⟨ap,bp,ep⟩ := masses
  have bal := (diagonal_general_moment_balance m hmR).1
  have pc : (P.card.choose 2:ℝ)*a=1 := by
    have h := diagonal_pair_count P.card hm
    change (P.card.choose 2:ℝ)*2=m*(m-1) at h
    dsimp [a]
    field_simp [mp.ne',m1.ne']
    linarith
  let μ := fun B : Finset ℕ=>(if B.card=2 then a else 0)+(if B=∅ then a+b-1 else 0)
  let ν := fun B : Finset ℕ=>(if B=P then a else 0)+(if B.card=1 then b/m else 0)
  have intμ (g : Finset ℕ→ℝ) :
      (∑ B∈P.powerset,μ B*g B)=
        a*(∑ B∈P.powersetCard 2,g B)+(a+b-1)*g ∅ := by
    simp only [μ,add_mul,sum_add_distrib,ite_mul,zero_mul,← sum_filter,← powersetCard_eq_filter]
    rw [← mul_sum]
    have e : P.powerset.filter (fun B=>B=∅)={∅} := by ext B; simp; intro h; rw [h]; exact empty_subset _
    rw [e,sum_singleton]
  have intν (g : Finset ℕ→ℝ) :
      (∑ B∈P.powerset,ν B*g B)=
        a*g P+(b/m)*(∑ B∈P.powersetCard 1,g B) := by
    simp only [ν,add_mul,sum_add_distrib,ite_mul,zero_mul,← sum_filter,← powersetCard_eq_filter]
    have e : P.powerset.filter (fun B=>B=P)={P} := by ext B; simp; intro h; rw [h]
    rw [e,sum_singleton,← mul_sum]
  have intCount (E : Finset ℕ) (es : E⊆P) (k : ℕ) (ek : E.card≤k) :
      (∑ B∈P.powersetCard k,if E⊆B then (1:ℝ) else 0)=
        ((P.card-E.card).choose (k-E.card):ℝ) := by
    rw [← sum_filter]
    simp [diagonal_containing_count P E k es ek]
  have intZero (E : Finset ℕ) (k : ℕ) (ek : k<E.card) :
      (∑ B∈P.powersetCard k,if E⊆B then (1:ℝ) else 0)=0 := by
    apply sum_eq_zero
    intro B hb
    apply if_neg
    intro h
    have hc := card_le_card h
    rw [(mem_powersetCard.mp hb).2] at hc
    omega
  refine ⟨μ,ν,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro B _
    constructor
    · exact add_nonneg (by split <;> first | assumption | positivity)
        (by split <;> first | assumption | positivity)
    · exact add_nonneg (by split <;> first | assumption | positivity)
        (by split <;> positivity)
  · intro B hB hn
    have h : B.card=2 ∨ B=∅ := by
      by_cases h : B.card=2
      · exact Or.inl h
      · right
        by_contra ne
        exact hn (by simp [μ,h,ne])
    rcases h with h|h
    · rw [h]; norm_num
    · rw [h]; norm_num
  · have e := intμ (fun _=>1)
    simp only [mul_one,sum_const,nsmul_eq_mul,card_powersetCard] at e
    rw [e,mul_comm a,pc]
    ring
  · have e := intν (fun _=>1)
    simp only [mul_one,sum_const,nsmul_eq_mul,card_powersetCard,Nat.choose_one_right] at e
    rw [e]
    change a+b/m*m=a+b
    field_simp [mp.ne']
  · intro D ds cost
    let E := D.erase f
    have es : E⊆P := by
      intro x hx
      exact (mem_insert.mp (ds (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
    have ec : E.card≤2 := by
      have ep : 0≤(if f∈D then (4:ℝ)/17 else 0) := by split <;> norm_num
      have h : (E.card:ℝ)<3 := by change (6:ℝ)/17*E.card+_≤1 at cost; linarith
      have hn : E.card<3 := by exact_mod_cast h
      omega
    have pred (B : Finset ℕ) : D⊆insert f B ↔ E⊆B := by
      constructor
      · intro h x hx
        exact (mem_insert.mp (h (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      · intro h x hx
        by_cases e : x=f
        · simp [e]
        · exact mem_insert_of_mem (h (mem_erase.mpr ⟨e,hx⟩))
    simp_rw [pred]
    have eμ := intμ (fun B=>if E⊆B then 1 else 0)
    have eν := intν (fun B=>if E⊆B then 1 else 0)
    simp only [mul_ite,mul_one,mul_zero] at eμ eν
    rw [eμ,eν,if_pos es]
    have cases : E.card=0 ∨ E.card=1 ∨ E.card=2 := by omega
    rcases cases with h|h|h
    · have z : E=∅ := card_eq_zero.mp h
      rw [intCount E es 2 (by omega),intCount E es 1 (by omega),h,Nat.sub_zero,Nat.sub_zero,
        Nat.choose_one_right,z,if_pos (empty_subset _)]
      rw [mul_comm a,pc]
      change 1+(a+b-1)=a+b/m*m
      field_simp [mp.ne']
      <;> ring
    · have ne : ¬E⊆∅ := fun h'=>by have z:=card_le_card h'; simp [h] at z
      rw [intCount E es 2 (by omega),intCount E es 1 (by omega),h,if_neg ne]
      norm_num only [Nat.reduceSub,Nat.choose_one_right,Nat.choose_zero_right,Nat.cast_one,mul_one,add_zero]
      rw [Nat.cast_sub (by omega : 1≤P.card),Nat.cast_one]
      change a*(m-1)=a+b/m
      rw [bal]
      dsimp [a]
      field_simp [mp.ne',m1.ne']
      <;> ring
    · have ne : ¬E⊆∅ := fun h'=>by have z:=card_le_card h'; simp [h] at z
      rw [intCount E es 2 (by omega),intZero E 1 (by omega),h,if_neg ne]
      norm_num
  · rw [intμ]
    have e : (∑ B∈P.powersetCard 2,max ((B.card:ℝ)+v-2) 0)=
        (P.card.choose 2:ℝ)*v := by
      calc
        _ = ∑ B∈P.powersetCard 2,v := by
          apply sum_congr rfl
          intro B hb
          rw [(mem_powersetCard.mp hb).2]
          rw [show ((2:ℕ):ℝ)+v-2=v by push_cast; ring,max_eq_left vp.le]
        _ = _ := by simp [card_powersetCard,nsmul_eq_mul] <;> ring
    rw [e,show max (((∅:Finset ℕ).card:ℝ)+v-2) 0=0 by norm_num only [card_empty,Nat.cast_zero,zero_add]; exact max_eq_right (by linarith),mul_zero,add_zero]
    rw [← mul_assoc,mul_comm a,pc,one_mul]
  · rw [intν]
    have e : (∑ B∈P.powersetCard 1,max ((B.card:ℝ)+v-1) 0)=m*v := by
      calc
        _ = ∑ B∈P.powersetCard 1,v := by
          apply sum_congr rfl
          intro B hb
          rw [(mem_powersetCard.mp hb).2]
          rw [show ((1:ℕ):ℝ)+v-1=v by push_cast; ring,max_eq_left vp.le]
        _ = _ := by simp [m,card_powersetCard,nsmul_eq_mul]
    rw [e,max_eq_left (by change 0≤m+v-1; linarith)]
    have eq : b/m*(m*v)=b*v := by field_simp [mp.ne'] <;> ring
    rw [eq]
    change a*(m+v-1)+b*v=_
    convert diagonal_general_penalty m v hmR using 1 <;> ring
  · rw [intμ]
    have e : (∑ B∈P.powersetCard 2,max ((B.card:ℝ)+v-1) 0)=
        (P.card.choose 2:ℝ)*(1+v) := by
      calc
        _ = ∑ B∈P.powersetCard 2,(1+v) := by
          apply sum_congr rfl
          intro B hb
          rw [(mem_powersetCard.mp hb).2]
          rw [show ((2:ℕ):ℝ)+v-1=1+v by push_cast; ring,max_eq_left (by linarith)]
        _ = _ := by simp [card_powersetCard,nsmul_eq_mul] <;> ring
    have emptyHinge : max (((∅:Finset ℕ).card:ℝ)+v-1) 0=0 := by
      norm_num only [card_empty,Nat.cast_zero,zero_add]
      exact max_eq_right (by linarith)
    rw [e,emptyHinge,mul_zero,add_zero]
    rw [← mul_assoc,mul_comm a,pc,one_mul]

end
end Erdos708
