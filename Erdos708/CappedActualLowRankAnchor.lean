import Erdos708.CappedActualOmittedTail
import Erdos708.CappedActualProfileBridge
import Erdos708.CappedActualExternalPool
import Erdos708.Atoms

namespace Erdos708
open Finset
noncomputable section

/-- §7 low total rank: cubic and root-square bounds for positive labelled
full atoms, allowing the singleton escape in the source proof. -/
theorem capped_bounded_full_atom_anchor_selection {ι : Type*} (S : Finset ι) (v : ι→ℕ) (z : ι→ℝ)
    (N : ℕ) (s σ : ℝ)
    (pos : ∀ p ∈ S, 0 < v p) (price : ∀ p ∈ S, z p ≤ 1)
    (size : S.prod v ≤ N) (sn : 0 ≤ s) (su : s < 1) (sp : 0 < σ)
    (over : 2+2*σ < s+S.sum z) :
    ∃ D ⊆ S, ∃ p ∈ D, 1+σ < s+D.sum z ∧
      (D.prod v)^2 ≤ N*v p ∧ (D.prod v)^3 ≤ N^2 := by
  classical
  obtain ⟨G,T,dis,un,gb,tb⟩ := atom_partition v S pos
  have gs : G ⊆ S := un ▸ subset_union_left
  have ts : T ⊆ S := un ▸ subset_union_right
  have gbound (p : ι) (hp : p ∈ G) : (G.prod v)^2 ≤ N*v p :=
    (gb p hp).trans (Nat.mul_le_mul_right (v p) size)
  have tbound (p : ι) (hp : p ∈ T) : (T.prod v)^2 ≤ N*v p :=
    (tb p hp).trans (Nat.mul_le_mul_right (v p) size)
  have split : G.sum z+T.sum z = S.sum z := by rw [← sum_union dis,un]
  have np : 0 < N := (prod_pos pos).trans_le size
  have smallLoad (D : Finset ι) (ds : D ⊆ S)
      (bound : ∀ p ∈ D, (D.prod v)^2 ≤ N*v p)
      (bad : ¬ (D.prod v)^3 ≤ N^2) : D.sum z ≤ 1 := by
    have hc : D.card ≤ 1 := by
      by_contra! h
      exact bad (mixed_atom_cube v D N (fun p hp => pos p (ds hp)) (by omega) bound)
    calc
      _ ≤ ∑ _p ∈ D, (1:ℝ) := sum_le_sum (fun p hp => price p (ds hp))
      _ = (D.card:ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hc
  have oneCube (bad : ¬ (G.prod v)^3 ≤ N^2) : (T.prod v)^3 ≤ N^2 := by
    by_contra! tbad
    have gbad : N^2 < (G.prod v)^3 := lt_of_not_ge bad
    have large : N^2*N^2 < (G.prod v)^3*(T.prod v)^3 :=
      (mul_lt_mul_of_pos_right gbad (pow_pos np 2)).trans_le
        (Nat.mul_le_mul_left _ tbad.le)
    have prodle : G.prod v*T.prod v ≤ N := by rw [← prod_union dis,un]; exact size
    have small : (G.prod v)^3*(T.prod v)^3 ≤ N^2*N^2 := by
      calc
        _ = (G.prod v*T.prod v)^3 := by ring
        _ ≤ N^3 := pow_le_pow_left₀ (Nat.zero_le _) prodle 3
        _ ≤ N^4 := Nat.pow_le_pow_right np (by norm_num)
        _ = _ := by ring
    exact (not_lt_of_ge small) large
  have chooseD (D : Finset ι) (ds : D ⊆ S)
      (bound : ∀ p ∈ D, (D.prod v)^2 ≤ N*v p)
      (cube : (D.prod v)^3 ≤ N^2) (sat : 1+σ < s+D.sum z) :
      ∃ D ⊆ S, ∃ p ∈ D, 1+σ < s+D.sum z ∧
        (D.prod v)^2 ≤ N*v p ∧ (D.prod v)^3 ≤ N^2 := by
    have dne : D.Nonempty := by
      rcases D.eq_empty_or_nonempty with h|h
      · rw [h,sum_empty] at sat
        linarith
      · exact h
    obtain ⟨p,hp⟩ := dne
    exact ⟨D,ds,p,hp,sat,bound p hp,cube⟩
  by_cases gc : (G.prod v)^3 ≤ N^2
  · by_cases gsat : 1+σ < s+G.sum z
    · exact chooseD G gs gbound gc gsat
    · have tc : (T.prod v)^3 ≤ N^2 := by
        by_contra! h
        have tl := smallLoad T ts tbound (not_le.mpr h)
        linarith only [gsat,tl,over,split,sp]
      exact chooseD T ts tbound tc (by linarith only [gsat,split,over,sn])
  · have gl := smallLoad G gs gbound gc
    exact chooseD T ts tbound (oneCube gc) (by linarith only [gl,split,over,sp])

/-- For canonical source rows the full exterior labels multiply to the
entire quotient by the exact small-prime profile. -/
theorem capped_actual_external_atom_product (M U b : ℕ) (hb : b∈window 0 M) :
    (cappedActualExternalAtoms M U b).prod cappedActualAtomValue =
      b/slowActualProfile U b := by
  classical
  let h := slowActualProfile U b
  let x := b/h
  have bp := (mem_Ioc.mp hb).1
  obtain ⟨hp,divs,small,clean⟩ := slowActualProfile_spec U b bp
  have xp : 0<x := Nat.div_pos (Nat.le_of_dvd bp divs) hp
  have xb : x∣b := ⟨h,(Nat.div_mul_cancel divs).symm⟩
  have bM : b≤M := by simpa only [zero_add] using (mem_Ioc.mp hb).2
  have xM : x≤M := (Nat.div_le_self _ _).trans bM
  have prof (p : ℕ) (pp : p.Prime) (out : U<p) : h.factorization p=0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro dh
    have mem := mem_range.mp (mem_filter.mp (small p pp dh)).1
    omega
  have fact (p : ℕ) (pp : p.Prime) (out : U<p) : x.factorization p=b.factorization p := by
    change (b/h).factorization p=_
    rw [Nat.factorization_div divs,Finsupp.tsub_apply,prof p pp out,tsub_zero]
  let P := x.primeFactors
  let map := fun p : ℕ => (p,x.factorization p)
  have eql : cappedActualExternalAtoms M U b=P.image map := by
    ext u
    rcases u with ⟨p,j⟩
    constructor
    · intro hu
      obtain ⟨ex,pu⟩ := mem_filter.mp hu
      obtain ⟨pM,hj,be⟩ := (mem_cappedActualAtoms M b (p,j)).mp ex
      have pp := (mem_filter.mp pM).2
      have eq := (fact p pp pu).trans be
      have pd : p∣x := pp.dvd_iff_one_le_factorization xp.ne' |>.mpr
        (by rw [eq]; exact hj)
      exact mem_image.mpr ⟨p,Nat.mem_primeFactors.mpr ⟨pp,pd,xp.ne'⟩,Prod.ext rfl eq⟩
    · intro hu
      obtain ⟨q,hq,eq⟩ := mem_image.mp hu
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp hq
      have out : U<q := by
        by_contra! h
        exact clean q (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h),pp⟩) pd
      have qM : q∈primesTo M := mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_of_dvd xp pd).trans xM)),pp⟩
      exact mem_filter.mpr ⟨(mem_cappedActualAtoms M b (q,x.factorization q)).mpr
        ⟨qM,pp.factorization_pos_of_dvd xp.ne' pd,(fact q pp out).symm⟩,out⟩
  rw [eql,prod_image (fun p _ q _ e => congrArg Prod.fst e)]
  exact Nat.factorization_prod_pow_eq_self xp.ne'

/-- The selected significant anchor for the low-total-rank exclusion,
including the exact complement, which supplies the normalized source count. -/
theorem capped_actual_low_total_rank_anchor
    (M U b R r : ℕ) (κ σ : ℝ) (z : ℕ→ℝ)
    (hb : b∈window 0 M) (price : ∀ p ∈ primesTo M, 0≤z p) (sp : 0<σ)
    (wholeRank : (cappedActualExternalAtoms M U b).card≤r)
    (sigRank : (cappedActualSignificantAtoms M U b κ z).card≤R)
    (unsat : cappedActualLoad M z (slowActualProfile U b)<1)
    (over : 2+2*σ < cappedActualLoad M z (slowActualProfile U b)+
      (cappedActualSignificantAtoms M U b κ z).sum (cappedActualAtomPrice z)) :
    let h := slowActualProfile U b
    ∃ D⊆cappedActualSignificantAtoms M U b κ z, ∃ q∈D,
      1+σ < cappedActualLoad M z h+D.sum (cappedActualAtomPrice z) ∧
      D.card≤R ∧
      (D.prod cappedActualAtomValue)^2≤(M/h)*cappedActualAtomValue q ∧
      (D.prod cappedActualAtomValue)^3≤(M/h)^2 ∧
      b∈cappedActualExactBank 0 M (h*D.prod cappedActualAtomValue) U ∧
      ∃ E⊆cappedSourceExternalPool M U, E.card≤r ∧
        E.prod cappedActualAtomValue = b/(h*D.prod cappedActualAtomValue) := by
  classical
  intro h
  let S := cappedActualSignificantAtoms M U b κ z
  let T := cappedActualExternalAtoms M U b
  let v := cappedActualAtomValue
  let w := cappedActualAtomPrice z
  have ST : S⊆T := filter_subset _ _
  have known (u : ℕ×ℕ) (hu : u∈T) := (mem_cappedActualAtoms M b u).mp (mem_filter.mp hu).1
  have tp (u : ℕ×ℕ) (hu : u∈T) : 0<v u := pow_pos (mem_filter.mp (known u hu).1).2.pos _
  have bp := (mem_Ioc.mp hb).1
  obtain ⟨hp,divs,sm,clean⟩ := slowActualProfile_spec U b bp
  have bM : b≤M := by simpa using (mem_Ioc.mp hb).2
  have exactP : T.prod v=b/h := capped_actual_external_atom_product M U b hb
  have maxP : S.prod v≤M/h := calc
    _ ≤ T.prod v := prod_le_prod_of_subset_of_one_le' ST (fun u hu _ => tp u hu)
    _ = _ := exactP
    _ ≤ _ := Nat.div_le_div_right bM
  have s0 : 0≤cappedActualLoad M z h := by
    apply sum_nonneg
    intro p pm
    exact le_min (mul_nonneg (price p pm) (Nat.cast_nonneg _)) zero_le_one
  obtain ⟨D,DS,q,qD,big,sq,cube⟩ :=
    capped_bounded_full_atom_anchor_selection S v w (M/h) (cappedActualLoad M z h) σ
      (fun p pp => tp p (ST pp)) (fun _ _ => min_le_right _ _) maxP s0 unsat sp over
  have DT := DS.trans ST
  have bank : b∈cappedActualExactBank 0 M h U := by
    have src := capped_saturated_smooth_bank 0 M U b hb
    simpa only [← capped_actual_profile_eq_smooth U b bp] using src
  have bank' := capped_actual_exact_bank_extend_omitted 0 M h U b D hp bank
    (fun p pp => (mem_filter.mp (DT pp)).1) (by
      intro p pp
      have ext := (mem_filter.mp (DT pp)).2
      refine ⟨ext,?_⟩
      intro dh
      have pp' := (mem_filter.mp (known p (DT pp)).1).2
      have pm := mem_range.mp (mem_filter.mp (sm p.1 pp' dh)).1
      omega)
  let E := T\D
  have ET : E⊆T := sdiff_subset
  have eprod : E.prod v*D.prod v=b/h := (prod_sdiff DT).trans exactP
  have eq : b=E.prod v*(h*D.prod v) := by
    calc
      _ = (b/h)*h := (Nat.div_mul_cancel divs).symm
      _ = _ := by rw [← eprod]; ring
  have dpos : 0<D.prod v := prod_pos (fun p pm => tp p (DT pm))
  have ep : E.prod v=b/(h*D.prod v) := by
    rw [eq,Nat.mul_div_cancel _ (Nat.mul_pos hp dpos)]
  exact ⟨D,DS,q,qD,big,(card_le_card DS).trans sigRank,sq,cube,bank',E,
    ET.trans (capped_actual_external_atoms_subset_pool M U b hb),
    (card_le_card ET).trans wholeRank,ep⟩

end
end Erdos708
