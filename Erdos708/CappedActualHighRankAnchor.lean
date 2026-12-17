import Erdos708.CappedActualOmittedTail
import Erdos708.Atoms
namespace Erdos708
open Finset
private theorem capped_cheapest_atoms {ι : Type*} (S : Finset ι) (z : ι → ℝ) (k : ℕ) (hk : k ≤ S.card) :
    ∃ C ⊆ S, C.card = k ∧ (S.card:ℝ)*C.sum z ≤ (k:ℝ)*S.sum z := by
  classical
  have pick : ∃ C ⊆ S, C.card = k ∧ ∀ p ∈ C, ∀ q ∈ S \ C, z p ≤ z q := by
    induction k with
    | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
    | succ k ih =>
      obtain ⟨C,cs,ce,h⟩ := ih (by omega)
      have ne : (S \ C).Nonempty := card_pos.mp (by rw [card_sdiff cs]; omega)
      obtain ⟨p,hp,cheap⟩ := exists_min_image _ z ne
      obtain ⟨ps,pc⟩ := mem_sdiff.mp hp
      refine ⟨insert p C,insert_subset_iff.mpr ⟨ps,cs⟩,by rw [card_insert_of_not_mem pc,ce],?_⟩
      intro i hi q hq
      have qc : q ∈ S \ C := mem_sdiff.mpr ⟨(mem_sdiff.mp hq).1,
        fun a => (mem_sdiff.mp hq).2 (mem_insert_of_mem a)⟩
      rcases mem_insert.mp hi with rfl | b
      · exact cheap q qc
      · exact h i b q qc
  obtain ⟨C,cs,ce,h⟩ := pick
  refine ⟨C,cs,ce,?_⟩
  have b : (∑ p ∈ C, ∑ _q ∈ S \ C, z p) ≤ ∑ _p ∈ C, ∑ q ∈ S \ C, z q :=
    sum_le_sum fun p hp => sum_le_sum (h p hp)
  simp only [sum_const,nsmul_eq_mul,← mul_sum,card_sdiff cs,
    Nat.cast_sub (card_le_card cs),ce] at b
  have e : (S \ C).sum z + C.sum z = S.sum z := sum_sdiff cs
  rw [Nat.cast_sub hk] at b
  rw [← e]
  nlinarith only [b]

private theorem capped_pruned_valued_atoms {ι : Type*} [DecidableEq ι] (S : Finset ι) (v : ι → ℕ) (z : ι → ℝ) (s δ θ : ℝ) (k : ℕ)
    (pr : ∀ p ∈ S, 0 < v p) (pos : ∀ p ∈ S, 0 ≤ z p)
    (sp : 0 ≤ s) (su : s < 1) (dp : 0 < δ) (du : δ ≤ 1)
    (over : 2+δ < s+S.sum z)
    (quota : (k:ℝ) ≤ δ/64*S.card)
    (light : ∀ T ⊆ S, (T.filter (fun p => z p < θ)).sum z ≤ δ/64) :
    ∃ C ⊆ S, C.card = k ∧ ∃ D ⊆ S \ C, D.Nonempty ∧
      1+δ/4 < s+D.sum z ∧ ∀ p ∈ D, θ ≤ z p ∧
        (D.prod v)^2 ≤ (S \ C).prod v * v p := by
  classical
  have sn : 0 < S.card := by
    by_contra! h
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    simp [e] at over
    linarith
  have sr : (0:ℝ) < S.card := by exact_mod_cast sn
  have sk : k ≤ S.card := by
    have a : (k:ℝ) ≤ S.card := quota.trans (by nlinarith)
    exact_mod_cast a
  obtain ⟨C,cs,ce,cheap⟩ := capped_cheapest_atoms S z k sk
  have budget : C.sum z ≤ δ/64*S.sum z := by
    apply le_of_mul_le_mul_left _ sr
    exact cheap.trans ((mul_le_mul_of_nonneg_right quota (sum_nonneg pos)).trans (by apply le_of_eq; ring))
  let T := S \ C
  let R := T.filter (fun p => θ ≤ z p)
  have ts : T ⊆ S := fun _ h => (mem_sdiff.mp h).1
  have rt : R ⊆ T := filter_subset _ _
  have rs := rt.trans ts
  have eq : R.sum z + (T.filter (fun p => z p < θ)).sum z = T.sum z := by
    simpa only [R,not_le] using sum_filter_add_sum_filter_not T (fun p => θ ≤ z p) z
  have st : T.sum z + C.sum z = S.sum z := sum_sdiff cs
  have big : 2+δ/2 < s+R.sum z := by
    have a := mul_pos (show 0 < 1-δ/64 by linarith) (sub_pos.mpr over)
    nlinarith only [a,mul_nonneg dp.le sp,mul_nonneg dp.le (sub_nonneg.mpr du),
      dp,budget,eq,st,light T ts]
  obtain ⟨G,H,dis,un,g,h⟩ := atom_partition v R (fun p hp => pr p (rs hp))
  have split : G.sum z + H.sum z = R.sum z := by rw [← sum_union dis,un]
  have prodle : R.prod v ≤ T.prod v := by
    have a : 1 ≤ (T \ R).prod v :=
      Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun p hp => (pr p (ts (mem_sdiff.mp hp).1)).ne')
    calc
      _ ≤ (T \ R).prod v * R.prod v := by simpa only [one_mul] using Nat.mul_le_mul_right (R.prod v) a
      _ = _ := prod_sdiff rt
  have takeBlock (D : Finset ι) (sub : D ⊆ R) (sat : 1+δ/4 < s+D.sum z)
      (sq : ∀ p ∈ D, (D.prod v)^2 ≤ R.prod v * v p) :
      D.Nonempty ∧ ∀ p ∈ D, θ ≤ z p ∧ (D.prod v)^2 ≤ T.prod v * v p := by
    constructor
    · by_contra em
      simp [not_nonempty_iff_eq_empty.mp em] at sat
      linarith
    · exact fun p hp => ⟨(mem_filter.mp (sub hp)).2,(sq p hp).trans (Nat.mul_le_mul_right (v p) prodle)⟩
  refine ⟨C,cs,ce,?_⟩
  by_cases a : 1+δ/4 < s+G.sum z
  · have sub : G ⊆ R := un ▸ subset_union_left
    have b := takeBlock G sub a g
    exact ⟨G,sub.trans rt,b.1,a,b.2⟩
  · have sub : H ⊆ R := un ▸ subset_union_right
    have c : 1+δ/4 < s+H.sum z := by linarith
    have b := takeBlock H sub c h
    exact ⟨H,sub.trans rt,b.1,c,b.2⟩

/-- §7 high-rank pruning on actual prime-power atoms. The largest retained
anchor root carries the weighted load and product-square budget, while the
cheapest discarded atoms supply a disjoint factorial-tail witness. -/
theorem capped_actual_high_rank_pruned_anchor (M U h b k j : ℕ)
    (S P : Finset (ℕ × ℕ)) (z : ℕ × ℕ → ℝ) (s δ θ : ℝ)
    (hp : 0 < h) (hb : b ∈ cappedActualExactBank 0 M h U)
    (actual : S ⊆ cappedActualAtoms M b) (pool : S ⊆ P)
    (outside : ∀ a ∈ S, U < a.1 ∧ ¬a.1 ∣ h)
    (pos : ∀ a ∈ S, 0 ≤ z a)
    (sp : 0 ≤ s) (su : s < 1) (dp : 0 < δ) (du : δ ≤ 1)
    (over : 2+δ < s+S.sum z) (quota : (k:ℝ) ≤ δ/64*S.card)
    (light : ∀ T ⊆ S, (T.filter (fun a => z a < θ)).sum z ≤ δ/64)
    (extra : j < k) :
    ∃ D ⊆ S, ∃ q ∈ D,
      1+δ/4 < s+D.sum z ∧ (∀ p ∈ D, θ ≤ z p ∧ cappedActualAtomValue p ≤ cappedActualAtomValue q) ∧
      h*U^k*(D.prod cappedActualAtomValue)^2 ≤ M*cappedActualAtomValue q ∧
      b ∈ cappedActualExactBank 0 M (h*D.prod cappedActualAtomValue) U ∧
      ∃ E ∈ P.powersetCard j, ∃ a : ℕ × ℕ, a ∉ E ∧
        insert a E ⊆ cappedActualAtoms M b ∧
        (∀ e ∈ insert a E, U < e.1 ∧ ¬e.1 ∣ h*D.prod cappedActualAtomValue) := by
  classical
  let v := cappedActualAtomValue
  have atm (a : ℕ × ℕ) (ha : a ∈ S) := (mem_cappedActualAtoms M b a).mp (actual ha)
  have apr (a : ℕ × ℕ) (ha : a ∈ S) := (mem_filter.mp (atm a ha).1).2
  obtain ⟨C,cs,ce,D,dt,dne,load,bal⟩ :=
    capped_pruned_valued_atoms S v z s δ θ k (fun a ha => pow_pos (apr a ha).pos _)
      pos sp su dp du over quota light
  let T := S \ C
  have ds : D ⊆ S := dt.trans (sdiff_subset)
  obtain ⟨q,hq,maxq⟩ := exists_max_image D v dne
  refine ⟨D,ds,q,hq,load,(fun p hp => ⟨(bal p hp).1,maxq p hp⟩),?_,?_,?_⟩
  · have cprod : U^k ≤ C.prod v := by
      rw [← ce, ← prod_const]
      exact prod_le_prod' (fun a ha =>
        (le_of_lt (outside a (cs ha)).1).trans
          (Nat.le_pow (Nat.one_le_iff_ne_zero.mpr (atm a (cs ha)).2.1.ne')))
    have hfull := capped_actual_exact_bank_extend_omitted 0 M h U b S hp hb actual outside
    have spos : 0 < S.prod v := prod_pos (fun a ha => pow_pos (apr a ha).pos _)
    have hmem := (capped_actual_exact_bank_mem_factorization 0 M _ U b (Nat.mul_pos hp spos)).mp hfull
    have bounds := mem_Ioc.mp hmem.1
    have hM : h*S.prod v ≤ M :=
      (Nat.le_of_dvd bounds.1 hmem.2.1).trans (by simpa using bounds.2)
    have eq : T.prod v*C.prod v = S.prod v := prod_sdiff cs
    calc
      _ ≤ h*U^k*((T.prod v)*v q) := Nat.mul_le_mul_left _ (bal q hq).2
      _ = h*(U^k*T.prod v)*v q := by ring
      _ ≤ h*(C.prod v*T.prod v)*v q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cprod))
      _ = (h*S.prod v)*v q := by rw [mul_comm (C.prod v), eq]
      _ ≤ M*v q := Nat.mul_le_mul_right _ hM
  · exact capped_actual_exact_bank_extend_omitted 0 M h U b D hp hb
      (ds.trans actual) (fun a ha => outside a (ds ha))
  · obtain ⟨E,ec,ej⟩ := exists_subset_card_eq (show j ≤ C.card by omega)
    have ne : (C \ E).Nonempty := card_pos.mp (by rw [card_sdiff ec,ce,ej]; omega)
    obtain ⟨a,ha⟩ := ne
    obtain ⟨ac,ae⟩ := mem_sdiff.mp ha
    have sub : insert a E ⊆ C := insert_subset_iff.mpr ⟨ac,ec⟩
    refine ⟨E,mem_powersetCard.mpr ⟨ec.trans (cs.trans pool),ej⟩,a,ae,
      sub.trans (cs.trans actual),fun e he => ⟨(outside e (cs (sub he))).1,?_⟩⟩
    intro ehd
    rcases (apr e (cs (sub he))).dvd_mul.mp ehd with eh | ed
    · exact (outside e (cs (sub he))).2 eh
    have Dpos : 0 < D.prod v := prod_pos (fun p pd => pow_pos (apr p (ds pd)).pos _)
    have fpos := (apr e (cs (sub he))).factorization_pos_of_dvd Dpos.ne' ed
    have zz := capped_actual_atom_product_valuation_absent D e.1 (fun p pd => apr p (ds pd)) (by
      intro p pd eq
      have es := cs (sub he)
      have ps := ds pd
      have pe : p = e := Prod.ext eq (by rw [← (atm p ps).2.2, ← (atm e es).2.2,eq])
      exact (mem_sdiff.mp (dt pd)).2 (pe.symm ▸ sub he))
    exact fpos.ne' zz

end Erdos708
