import Erdos708.CappedActualExternalPool
import Erdos708.CappedActualHighRankStrip
import Erdos708.CappedActualAssembly
namespace Erdos708
open Finset Filter
set_option maxHeartbeats 2000000

/-- §8: start the two product blocks with separate rare full atoms and
insert each remaining atom into the block of smaller current product. -/
theorem capped_rare_seeded_balance {α : Type*} [DecidableEq α]
    (S : Finset α) (e f : α) (v : α → ℕ)
    (ef : e ≠ f) (en : e ∉ S) (fn : f ∉ S)
    (pos : ∀ a ∈ insert e (insert f S), 0 < v a) :
    ∃ D E : Finset α, Disjoint D E ∧
      D ∪ E = insert e (insert f S) ∧ e ∈ D ∧ f ∈ E ∧
      (∃ q ∈ D, D.prod v ≤ E.prod v * v q) ∧
      (∃ q ∈ E, E.prod v ≤ D.prod v * v q) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      refine ⟨{e},{f}, by simpa using ef.symm, by ext x; simp [or_comm], by simp, by simp,
        ⟨e,by simp,?_⟩,⟨f,by simp,?_⟩⟩
      · simp only [prod_singleton]
        simpa using Nat.mul_le_mul_right (v e) (pos f (by simp))
      · simp only [prod_singleton]
        simpa using Nat.mul_le_mul_right (v f) (pos e (by simp))
  | @insert a S an ih =>
      have ae : a ≠ e := fun h => en (by simp [← h])
      have af : a ≠ f := fun h => fn (by simp [← h])
      have inc : insert e (insert f S) ⊆ insert e (insert f (insert a S)) := by
        intro x hx
        simpa only [mem_insert] using
          (show x=e ∨ x=f ∨ x=a ∨ x∈S from
            (mem_insert.mp hx).imp id
              (fun h => (mem_insert.mp h).imp id Or.inr))
      obtain ⟨D,E,dis,cover,he,hf,⟨q,hq,hl⟩,⟨p,hp,hr⟩⟩ :=
        ih (fun h => en (mem_insert_of_mem h)) (fun h => fn (mem_insert_of_mem h))
          (fun x hx => pos x (inc hx))
      have aout : a ∉ D ∪ E := by rw [cover]; simp [ae,af,an]
      have ad : a ∉ D := fun h => aout (mem_union_left E h)
      have aE : a ∉ E := fun h => aout (mem_union_right D h)
      have a1 : 1 ≤ v a := pos a (by simp)
      by_cases h : D.prod v ≤ E.prod v
      · refine ⟨insert a D,E,disjoint_insert_left.mpr ⟨aE,dis⟩,?_,
          mem_insert_of_mem he,hf,⟨a,mem_insert_self _ _,?_⟩,⟨p,hp,?_⟩⟩
        · rw [insert_union,cover]; ext x; simp only [mem_insert]; tauto
        · rw [prod_insert ad,mul_comm (v a)]; exact Nat.mul_le_mul_right _ h
        · rw [prod_insert ad]
          exact hr.trans (Nat.mul_le_mul_right _
            (by simpa using Nat.mul_le_mul_right (D.prod v) a1))
      · refine ⟨D,insert a E,disjoint_insert_right.mpr ⟨ad,dis⟩,?_,
          he,mem_insert_of_mem hf,⟨q,hq,?_⟩,⟨a,mem_insert_self _ _,?_⟩⟩
        · rw [union_insert,cover]; ext x; simp only [mem_insert]; tauto
        · rw [prod_insert aE]
          exact hl.trans (Nat.mul_le_mul_right _
            (by simpa using Nat.mul_le_mul_right (E.prod v) a1))
        · rw [prod_insert aE,mul_comm (v a)]; exact Nat.mul_le_mul_right _ (le_of_not_ge h)
/-- §8: actual source multiplicity at a fixed rooted full-atom bank with
one omitted atom in the rare pool and one further external atom. -/
theorem capped_actual_rare_omitted_multiplicity (M k U : ℕ)
    (R : Finset ℕ) (P : Finset (ℕ × ℕ)) (kp : 0 < k) (hu : 2 ≤ U)
    (rows : R ⊆ cappedActualExactBank 0 M k U)
    (witness : ∀ b ∈ R, ∃ e ∈ P, ∃ a : ℕ × ℕ, a ≠ e ∧
      insert a ({e} : Finset (ℕ × ℕ)) ⊆ cappedActualAtoms M b ∧
      (∀ j : ℕ × ℕ, j ∈ insert a ({e} : Finset (ℕ × ℕ)) → U < j.1 ∧ ¬j.1 ∣ k)) :
    let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
    let C := Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
    let μ := ∑ e ∈ P, 1/(cappedActualAtomValue e:ℝ)
    (R.card:ℝ) ≤ 72*C*((M:ℝ)/k*V)*μ := by
  classical
  have H := capped_actual_omitted_tail_selberg_factorial M k U 1 R P kp hu rows
    (by
      intro b hb
      obtain ⟨e,he,a,ane,atms,ext⟩ := witness b hb
      exact ⟨{e},mem_powersetCard.mpr ⟨singleton_subset_iff.mpr he,card_singleton e⟩,
        a,by simpa only [mem_singleton] using ane,atms,ext⟩)
  simpa using H

/-- §8: at least one of two separately seeded blocks is saturated,
and the largest atom in that block gives the root-slack inequality. -/
theorem capped_rare_seeded_saturated {α : Type*} [DecidableEq α]
    (S : Finset α) (e f : α) (v : α → ℕ) (z : α → ℝ)
    (s σ : ℝ) (h u M : ℕ)
    (ef : e ≠ f) (en : e ∉ S) (fn : f ∉ S)
    (pos : ∀ a ∈ insert e (insert f S), 0 < v a)
    (sp : 0 ≤ s)
    (load : 2+2*σ ≤ s+(insert e (insert f S)).sum z)
    (cap : h*u*(insert e (insert f S)).prod v ≤ M) :
    ∃ (D : Finset α) (q : α), D ⊆ insert e (insert f S) ∧ q ∈ D ∧
      (∀ a ∈ D, v a ≤ v q) ∧ 1+σ ≤ s+D.sum z ∧
      h*u*(D.prod v)^2 ≤ M*v q ∧ (e ∉ D ∨ f ∉ D) := by
  classical
  obtain ⟨D,E,dis,cov,he,hf,⟨q,hq,hl⟩,⟨p,hp,hr⟩⟩ :=
    capped_rare_seeded_balance S e f v ef en fn pos
  rw [← cov, sum_union dis] at load
  have prodEq : D.prod v * E.prod v = (insert e (insert f S)).prod v := by
    rw [← cov,prod_union dis]
  have geom (X Y : Finset α) (r r' : α) (hh : X.prod v ≤ Y.prod v*v r)
      (hm : v r ≤ v r') (hp : X.prod v * Y.prod v = (insert e (insert f S)).prod v) :
      h*u*(X.prod v)^2 ≤ M*v r' := by
    calc
      _ = (h*u*X.prod v)*X.prod v := by ring
      _ ≤ (h*u*X.prod v)*(Y.prod v*v r') :=
        Nat.mul_le_mul_left _ (hh.trans (Nat.mul_le_mul_left _ hm))
      _ = h*u*(X.prod v*Y.prod v)*v r' := by ring
      _ ≤ _ := by rw [hp]; exact Nat.mul_le_mul_right _ cap
  by_cases sat : 1+σ ≤ s+D.sum z
  · obtain ⟨r,hr',largest⟩ := exists_max_image D v ⟨q,hq⟩
    refine ⟨D,r,?_,hr',largest,sat,geom D E q r hl (largest q hq) prodEq,
      Or.inr (fun fd => disjoint_left.mp dis fd hf)⟩
    rw [← cov]; exact subset_union_left
  · have sat' : 1+σ ≤ s+E.sum z := by linarith
    obtain ⟨r,hr',largest⟩ := exists_max_image E v ⟨p,hp⟩
    refine ⟨E,r,?_,hr',largest,sat',
      geom E D p r hr (largest p hp) ((mul_comm _ _).trans prodEq),
      Or.inl (fun ed => disjoint_left.mp dis he ed)⟩
    rw [← cov]; exact subset_union_right

/-- §8: two rare labels force an actual saturated rooted source bank with
one rare omitted atom and a distinct omitted insignificant atom. -/
theorem capped_actual_two_rare_anchor (M U h b : ℕ)
    (S K : Finset (ℕ × ℕ)) (e f : ℕ × ℕ) (z : ℕ → ℝ)
    (s σ : ℝ) (u : ℕ) (hp : 0 < h)
    (bank : b ∈ cappedActualExactBank 0 M h U)
    (hs : S ⊆ cappedActualAtoms M b) (hk : K ⊆ cappedActualAtoms M b)
    (outside : ∀ a : ℕ × ℕ, a ∈ S ∪ K → U < a.1 ∧ ¬a.1 ∣ h)
    (dis : Disjoint S K) (kne : K.Nonempty)
    (he : e ∈ S) (hf : f ∈ S) (ef : e ≠ f)
    (umin : u ≤ K.prod cappedActualAtomValue) (sp : 0 ≤ s)
    (over : 2+2*σ ≤ s+S.sum (cappedActualAtomPrice z)) :
    ∃ (D : Finset (ℕ × ℕ)) (q g a : ℕ × ℕ),
      D ⊆ S ∧ q ∈ D ∧ (∀ j ∈ D, cappedActualAtomValue j ≤ cappedActualAtomValue q) ∧
      1+σ ≤ s+D.sum (cappedActualAtomPrice z) ∧
      h*u*(D.prod cappedActualAtomValue)^2 ≤ M*cappedActualAtomValue q ∧
      b ∈ cappedActualExactBank 0 M (h*D.prod cappedActualAtomValue) U ∧
      (g=e ∨ g=f) ∧ a ≠ g ∧ insert a ({g} : Finset (ℕ × ℕ)) ⊆ cappedActualAtoms M b ∧
      (∀ j : ℕ × ℕ, j ∈ insert a ({g} : Finset (ℕ × ℕ)) →
        U < j.1 ∧ ¬j.1 ∣ h*D.prod cappedActualAtomValue) := by
  classical
  let v := cappedActualAtomValue
  let T := (S.erase e).erase f
  have cover : insert e (insert f T) = S := by
    ext x; simp only [T,mem_insert,mem_erase]
    constructor
    · rintro (rfl|rfl|hh)
      · exact he
      · exact hf
      · exact hh.2.2
    · intro hx; by_cases xe : x=e
      · exact Or.inl xe
      · by_cases xf : x=f
        · exact Or.inr (Or.inl xf)
        · exact Or.inr (Or.inr ⟨xf,xe,hx⟩)
  have both : S∪K ⊆ cappedActualAtoms M b := union_subset hs hk
  have facts (j : ℕ × ℕ) (hj : j ∈ S∪K) :=
    (mem_cappedActualAtoms M b j).mp (both hj)
  have prime (j : ℕ × ℕ) (hj : j ∈ S∪K) := (mem_filter.mp (facts j hj).1).2
  have pos (j : ℕ × ℕ) (hj : j ∈ S∪K) : 0 < v j := pow_pos (prime j hj).pos _
  have ext := capped_actual_exact_bank_extend_omitted 0 M h U b (S∪K) hp bank both outside
  have ext' := (capped_actual_exact_bank_mem_factorization 0 M _ U b
    (Nat.mul_pos hp (prod_pos pos))).mp ext
  have bm := (mem_Ioc.mp ext'.1).2
  have hbpos : 0 < b := (mem_Ioc.mp ext'.1).1
  have cap : h*u*S.prod v ≤ M := calc
    _ ≤ h*(K.prod v)*S.prod v :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ umin)
    _ = h*((S∪K).prod v) := by rw [prod_union dis]; ring
    _ ≤ b := Nat.le_of_dvd hbpos ext'.2.1
    _ ≤ M := by simpa using bm
  obtain ⟨D,q,ds,hq,maxq,load,bal,om⟩ := capped_rare_seeded_saturated T e f v
    (cappedActualAtomPrice z) s σ h u M ef (by simp [T])
    (by simp [T]) (fun j hj => pos j (mem_union_left _ (cover ▸ hj))) sp
    (by rw [cover]; exact over) (by rw [cover]; exact cap)
  rw [cover] at ds
  have dbank := capped_actual_exact_bank_extend_omitted 0 M h U b D hp bank
    (ds.trans hs) (fun j hj => outside j (mem_union_left _ (ds hj)))
  obtain ⟨g,gs,gn,ge⟩ : ∃ g, g ∈ S ∧ g ∉ D ∧ (g=e ∨ g=f) := by
    rcases om with om|om
    · exact ⟨e,he,om,Or.inl rfl⟩
    · exact ⟨f,hf,om,Or.inr rfl⟩
  obtain ⟨a,ak⟩ := kne
  have nd : a ∉ D := fun hh => disjoint_left.mp dis (ds hh) ak
  have ane : a ≠ g := fun eq => disjoint_left.mp dis (eq ▸ gs) ak
  have sub : insert a ({g} : Finset (ℕ × ℕ)) ⊆ S ∪ K := insert_subset_iff.mpr
    ⟨mem_union_right _ ak,singleton_subset_iff.mpr (mem_union_left _ gs)⟩
  refine ⟨D,q,g,a,ds,hq,maxq,load,bal,dbank,ge,ane,sub.trans both,?_⟩
  intro j hj
  refine ⟨(outside j (sub hj)).1,?_⟩
  intro dj
  rcases (prime j (sub hj)).dvd_mul.mp dj with dj|dj
  · exact (outside j (sub hj)).2 dj
  · have no : j ∉ D := by
      rcases mem_insert.mp hj with rfl|hh
      · exact nd
      · have : j=g := mem_singleton.mp hh
        simpa [this] using gn
    have dp : 0 < D.prod v := prod_pos (fun l hl => pos l (mem_union_left _ (ds hl)))
    have fpos := (prime j (sub hj)).factorization_pos_of_dvd dp.ne' dj
    have zz := capped_actual_atom_product_valuation_absent D j.1
      (fun p pd => prime p (mem_union_left _ (ds pd))) (by
        intro p pd eq
        have same : p=j := Prod.ext eq (by
          rw [← (facts p (mem_union_left _ (ds pd))).2.2, ← (facts j (sub hj)).2.2,eq])
        exact no (same ▸ pd))
    exact fpos.ne' zz


def cappedSourceRarePool (M U : ℕ) (E : Finset ℕ) : Finset (ℕ × ℕ) :=
  (cappedSourceExternalPool M U).filter (fun a => a.1 ∈ E ∨ a.2 ≠ 1)

/-- The actual rare pool's reciprocal mass charges first powers only to E
and all exponent-at-least-two labels to the geometric external tail. -/
theorem capped_source_rare_pool_mass (M U : ℕ) (E : Finset ℕ) (hu : 1 ≤ U) (um : U ≤ M) :
    (∑ a ∈ cappedSourceRarePool M U E, 1/(cappedActualAtomValue a:ℝ)) ≤
      (∑ p ∈ E, 1/(p:ℝ))+1/(U:ℝ) := by
  classical
  rw [cappedSourceRarePool,sum_filter,capped_source_external_pool_sum]
  let P := primesTo M \ primesTo U
  let f (p j : ℕ) := (1:ℝ)/(p:ℝ)^j
  simp only [cappedActualAtomValue,Nat.cast_pow,Prod.fst,Prod.snd]
  change (∑ p ∈ P, ∑ j ∈ Icc 1 (Nat.log p M),
    if p ∈ E ∨ j ≠ 1 then f p j else 0) ≤ _
  have split (p : ℕ) (hp : p ∈ P) :
      (∑ j ∈ Icc 1 (Nat.log p M), if p∈E ∨ j≠1 then f p j else 0) =
      (if p∈E then 1/(p:ℝ) else 0) + ∑ j ∈ Icc 2 (Nat.log p M), f p j := by
    have pm := (mem_sdiff.mp hp).1
    have pp := (mem_filter.mp pm).2
    have pM : p ≤ M := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp pm).1)
    have pos : 1 ≤ Nat.log p M := Nat.le_log_of_pow_le pp.one_lt (by simpa using pM)
    have eq : Icc 1 (Nat.log p M) = insert 1 (Icc 2 (Nat.log p M)) := by
      ext j; simp only [mem_Icc,mem_insert]; omega
    rw [eq,sum_insert (by simp)]
    have inside (j : ℕ) (hj : j ∈ Icc 2 (Nat.log p M)) : j ≠ 1 :=
      fun h => by have := (mem_Icc.mp hj).1; omega
    rw [sum_congr rfl (fun j hj => if_pos (Or.inr (inside j hj)))]
    by_cases pe : p ∈ E <;> simp [pe,f]
  rw [sum_congr rfl split,sum_add_distrib]
  apply add_le_add
  · rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2) (fun _ _ _ => by positivity)
  · exact capped_external_higher_level_mass M U hu um

/-- §8 count-to-hinge aggregation for either rare-factor exclusion. It
keeps the fixed-label rare mass and the common-root moment distinct. -/
theorem capped_actual_rare_strip_credit :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      ∀ (s R : ℕ) (T : Finset ℕ) (P Q : Finset (ℕ × ℕ))
        (z : ℕ → ℝ) (σ θ : ℝ),
      0 < σ → 0 < θ →
      (∀ p ∈ primesTo M, 0 ≤ z p) →
      (∀ a ∈ P, a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2) →
      T ⊆ window 0 M →
      (∀ b ∈ T,
        let S := cappedActualExternalAtoms M U b
        let h := slowActualProfile U b
        let w := cappedActualAtomPrice z
        cappedActualLoad M z h < 1 ∧
        ∃ (D : Finset (ℕ × ℕ)) (q : ℕ × ℕ),
          D ⊆ S ∧ D ⊆ P ∧ q ∈ D ∧ 1+σ ≤ cappedActualLoad M z h+D.sum w ∧
          (∀ a ∈ D, θ ≤ w a) ∧
          h*U^4200*(D.prod cappedActualAtomValue)^2 ≤ M*cappedActualAtomValue q ∧
          b ∈ cappedActualExactBank 0 M (h*D.prod cappedActualAtomValue) U ∧
          (∃ L ∈ Q.powersetCard 1, ∃ a : ℕ × ℕ, a ∉ L ∧
            insert a L ⊆ cappedActualAtoms M b ∧
            (∀ e ∈ insert a L, U < e.1 ∧ ¬e.1 ∣ h*D.prod cappedActualAtomValue)) ∧ D.card ≤ R) →
      let C := 72*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
      let μ := ∑ e ∈ Q, 1/(cappedActualAtomValue e:ℝ)
      (T.card:ℝ) ≤
        ((C*μ)*
          (C*(2:ℝ)^R*Real.exp (∑ p ∈ P, (1:ℝ)/cappedActualAtomValue p)/(1/4:ℝ)^2)*
          ((1+σ)/σ)/θ)*
        (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
          max (cappedActualLoad M z b-1) 0) := by
  classical
  filter_upwards [capped_actual_adaptive_common_root_credit_transfer,capped_actual_adaptive_bank_geometry]
    with M transfer geometry
  intro A range lower U s R T P Q z σ θ sp tp price pr source inputs C μ
  obtain ⟨hu,_,_,_,_,_,_⟩ := geometry A range lower (cappedAdaptivePZero M A) le_rfl
  have up : 0 < U := by omega
  let h := slowActualProfile U
  let S := cappedActualExternalAtoms M U
  let w := cappedActualAtomPrice z
  let v := cappedActualAtomValue
  let Base := ℕ × (ℕ × ℕ)
  let N (key : Base) := M/(key.1*U^4200)
  have bp (b : ℕ) (hb : b ∈ T) : 0 < b := (mem_Ioc.mp (source hb)).1
  have prof (b : ℕ) (hb : b ∈ T) := slowActualProfile_spec U b (bp b hb)
  have sm (b : ℕ) (hb : b ∈ T) (p : ℕ) (pp : p.Prime) (pd : p ∣ h b) : p ≤ U :=
    Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp ((prof b hb).2.2.1 p pp pd)).1)
  have ex (b : ℕ) (hb : b ∈ T) := (inputs b hb).2
  let D (b : ℕ) : Finset (ℕ × ℕ) := if hb : b ∈ T then (ex b hb).choose else ∅
  let q (b : ℕ) : ℕ × ℕ := if hb : b ∈ T then (ex b hb).choose_spec.choose else (0,0)
  let key (b : ℕ) : Base := (h b,q b)
  have info (b : ℕ) (hb : b ∈ T) :
      D b ⊆ S b ∧ D b ⊆ P ∧ q b ∈ D b ∧ 1+σ ≤ cappedActualLoad M z (h b)+(D b).sum w ∧
      (∀ a ∈ D b, θ ≤ w a) ∧
      h b*U^4200*((D b).prod v)^2 ≤ M*v (q b) ∧
      b ∈ cappedActualExactBank 0 M (h b*(D b).prod v) U ∧
      (∃ E ∈ Q.powersetCard 1, ∃ a : ℕ × ℕ, a ∉ E ∧
        insert a E ⊆ cappedActualAtoms M b ∧
        (∀ e ∈ insert a E, U < e.1 ∧ ¬e.1 ∣ h b*(D b).prod v)) ∧ (D b).card ≤ R := by
    simpa only [D,q,dif_pos hb] using (ex b hb).choose_spec.choose_spec
  let J := T.image key
  let F (i : Base) := (T.filter (fun b => key b = i)).image D
  have anchorPool (b : ℕ) (hb : b ∈ T) : D b ⊆ P := fun a ha =>
    (info b hb).2.1 ha
  have keys (i : Base) (hi : i ∈ J) : 0 < i.1 ∧ i.1*U^4200*N i ≤ M ∧ i.2 ∈ P ∧
      (∀ p : ℕ, p.Prime → p ∣ i.1 → p ≤ U) ∧ θ ≤ w i.2 ∧ cappedActualLoad M z i.1 < 1 := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    have pos := (prof b hb).1
    refine ⟨pos,?_,anchorPool b hb (info b hb).2.2.1,sm b hb,
      (info b hb).2.2.2.2.1 _ (info b hb).2.2.1,(inputs b hb).1⟩
    exact Nat.mul_div_le M _
  have fam (i : Base) (hi : i ∈ J) (E : Finset (ℕ × ℕ)) (he : E ∈ F i) :
      E ⊆ P ∧ E.card ≤ R ∧ i.2 ∈ E ∧ (E.prod v)^2 ≤ N i*v i.2 ∧
      Set.InjOn Prod.fst (↑E : Set (ℕ × ℕ)) ∧ 1+σ ≤ cappedActualLoad M z (i.1*E.prod v) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp he
    have hb' : b ∈ T.filter (fun b => key b = i) := hb
    obtain ⟨bt,ki⟩ := mem_filter.mp hb'
    subst i
    clear hb hb'
    rename' bt => hb
    obtain ⟨ds,_,root,load,_,sq,_,_,rank⟩ := info b hb
    have pool := anchorPool b hb
    have qp : 0 < v (q b) := pow_pos (mem_filter.mp (pr _ (pool root)).1).2.pos _
    have inj := (capped_actual_exact_root_load M b z (D b) price (fun a ha =>
      (mem_cappedActualAtoms M b a).mp ((mem_filter.mp (ds ha)).1))).1
    refine ⟨pool,rank,root,
      capped_actual_high_rank_normalize_square M (h b) U 4200 _ _ (prof b hb).1 up qp (dvd_prod_of_mem _ root) (by omega) sq,
      inj,load.trans ?_⟩
    exact capped_actual_exact_label_load M U (h b) (D b) z (prof b hb).1
      (sm b hb) price (fun a ha => pr a (pool ha)) inj
  let V := ∏ p ∈ primesTo U, (1-1/(p:ℝ))
  let H (i : Base) := (M:ℝ)/i.1*V
  let coeff := C*μ
  have demand : (T.card:ℝ) ≤ coeff * ∑ i ∈ J, H i*∑ E ∈ F i, (1:ℝ)/(E.prod v:ℕ) := by
    apply capped_actual_root_assignment_demand T J F key D H coeff
      (fun b hb => ⟨mem_image_of_mem key hb,mem_image_of_mem D (mem_filter.mpr ⟨hb,rfl⟩)⟩)
    intro i hi E he
    let B := T.filter (fun b => key b = i ∧ D b = E)
    have kp : 0 < i.1*E.prod v :=
      Nat.mul_pos (keys i hi).1 (prod_pos (fun a ha => pow_pos
        (mem_filter.mp (pr a ((fam i hi E he).1 ha)).1).2.pos _))
    have bs : B ⊆ cappedActualExactBank 0 M (i.1*E.prod v) U := by
      intro b hb
      obtain ⟨bt,bk,bl⟩ := mem_filter.mp hb
      have actual := (info b bt).2.2.2.2.2.2.1
      rw [bl, show h b = i.1 from congrArg Prod.fst bk] at actual
      exact actual
    have tail (b : ℕ) (hb : b ∈ B) :
        ∃ L ∈ Q.powersetCard 1, ∃ a : ℕ × ℕ, a ∉ L ∧
          insert a L ⊆ cappedActualAtoms M b ∧
          (∀ e ∈ insert a L, U < e.1 ∧ ¬e.1 ∣ i.1*E.prod v) := by
      obtain ⟨bt,bk,bl⟩ := mem_filter.mp hb
      have actual := (info b bt).2.2.2.2.2.2.2.1
      rw [bl,show h b = i.1 from congrArg Prod.fst bk] at actual
      exact actual
    have sel := capped_actual_omitted_tail_selberg_factorial M (i.1*E.prod v) U 1 B Q kp hu bs tail
    simp only [pow_one,Nat.factorial_one,Nat.cast_one,div_one] at sel
    refine sel.trans_eq ?_
    change C*((M:ℝ)/↑(i.1*E.prod v)*V)*μ = _
    dsimp [coeff,H]
    rw [Nat.cast_mul,div_mul_eq_div_div]
    ring
  exact transfer A range lower s R T J P F N z σ θ coeff
    sp tp (by positivity) price pr keys fam demand




/-- §8 (16): a regular anchor can omit an actual rare atom and one
insignificant atom without changing the exponents of its exact bank. -/
theorem capped_actual_rare_outside_regular_anchor (M U h b : ℕ)
    (D : Finset (ℕ × ℕ)) (e a : ℕ × ℕ) (hp : 0 < h)
    (base : b ∈ cappedActualExactBank 0 M h U)
    (actual : D ∪ insert a ({e} : Finset (ℕ × ℕ)) ⊆ cappedActualAtoms M b)
    (external : ∀ j ∈ D ∪ insert a ({e} : Finset (ℕ × ℕ)), U < j.1 ∧ ¬j.1 ∣ h)
    (en : e ∉ D) (an : a ∉ D) :
    b ∈ cappedActualExactBank 0 M (h*D.prod cappedActualAtomValue) U ∧
    (∀ j ∈ insert a ({e} : Finset (ℕ × ℕ)), U < j.1 ∧ ¬j.1 ∣ h*D.prod cappedActualAtomValue) := by
  classical
  let v := cappedActualAtomValue
  let F := D ∪ insert a ({e} : Finset (ℕ × ℕ))
  have fact (j : ℕ × ℕ) (hj : j ∈ F) :=
    (mem_cappedActualAtoms M b j).mp (actual hj)
  have prime (j : ℕ × ℕ) (hj : j ∈ F) := (mem_filter.mp (fact j hj).1).2
  refine ⟨capped_actual_exact_bank_extend_omitted 0 M h U b D hp base
    (fun j hj => actual (mem_union_left _ hj))
    (fun j hj => external j (mem_union_left _ hj)),?_⟩
  intro j hj
  have jf : j ∈ F := mem_union_right _ hj
  refine ⟨(external j jf).1,?_⟩
  intro dj
  rcases (prime j jf).dvd_mul.mp dj with dj|dj
  · exact (external j jf).2 dj
  · have no : j ∉ D := by
      rcases mem_insert.mp hj with rfl|hh
      · exact an
      · have : j=e := mem_singleton.mp hh
        simpa [this] using en
    have dp : 0 < D.prod v := prod_pos (fun l hl => pow_pos (prime l (mem_union_left _ hl)).pos _)
    have fpos := (prime j jf).factorization_pos_of_dvd dp.ne' dj
    have zz := capped_actual_atom_product_valuation_absent D j.1
      (fun p pd => prime p (mem_union_left _ pd)) (by
        intro p pd eq
        have same : p=j := Prod.ext eq (by
          rw [← (fact p (mem_union_left _ pd)).2.2, ← (fact j jf).2.2,eq])
        exact no (same ▸ pd))
    exact fpos.ne' zz

/-- §8: both source rare-factor exclusions satisfy the actual root-credit
input, once the previously proved insignificance-product and rank bounds
have been applied to the surviving rows. -/
theorem capped_actual_rare_exclusion_credit :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      ∀ (s R : ℕ) (T : Finset ℕ) (P : Finset (ℕ × ℕ)) (E : Finset ℕ)
        (z : ℕ → ℝ) (σ θ : ℝ),
      0 < σ → 0 < θ →
      (∀ p ∈ primesTo M, 0 ≤ z p) →
      (∀ a ∈ P, a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2) →
      T ⊆ window 0 M →
      (∀ b ∈ T,
        let S := (cappedActualExternalAtoms M U b).filter (fun a => θ < cappedActualAtomPrice z a)
        let K := cappedActualExternalAtoms M U b \ S
        let h := slowActualProfile U b
        let w := cappedActualAtomPrice z
        let cs := cappedActualLoad M z h
        S ⊆ P ∧ S.card ≤ R ∧ cs < 1 ∧ K.Nonempty ∧
        U^4200 ≤ K.prod cappedActualAtomValue ∧
        ((∃ (e f : ℕ × ℕ), e ∈ S ∧ f ∈ S ∧ e ≠ f ∧
            (e.1 ∈ E ∨ e.2 ≠ 1) ∧ (f.1 ∈ E ∨ f.2 ≠ 1) ∧
            2+2*σ ≤ cs+S.sum w) ∨
          ∃ (e : ℕ × ℕ) (D : Finset (ℕ × ℕ)) (q : ℕ × ℕ),
            e ∈ S ∧ (e.1 ∈ E ∨ e.2 ≠ 1) ∧ D ⊆ S ∧ q ∈ D ∧
            (∀ a ∈ D, a.1 ∉ E ∧ a.2 = 1) ∧
            1+σ ≤ cs+D.sum w ∧
            h*U^4200*(D.prod cappedActualAtomValue)^2 ≤ M*cappedActualAtomValue q)) →
      U ≤ M →
      let C := 72*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
      let μ := (∑ e ∈ E, 1/(e:ℝ))+1/(U:ℝ)
      (T.card:ℝ) ≤
        ((C*μ)*
          (C*(2:ℝ)^R*Real.exp (∑ p ∈ P, (1:ℝ)/cappedActualAtomValue p)/(1/4:ℝ)^2)*
          ((1+σ)/σ)/θ)*
        (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
          max (cappedActualLoad M z b-1) 0) := by
  classical
  filter_upwards [capped_actual_rare_strip_credit,capped_actual_adaptive_bank_geometry]
    with M transfer geometry
  intro A range lower U s R T P E z σ θ sp tp price pr src inputs um C μ
  obtain ⟨hu,_,_,_,_,_,_⟩ := geometry A range lower (cappedAdaptivePZero M A) le_rfl
  let Q := cappedSourceRarePool M U E
  let v := cappedActualAtomValue
  let w := cappedActualAtomPrice z
  let Y : ℝ := ∑ b ∈ (window s M).filter
    (fun b => cappedActualLoad M z (slowActualProfile U b) < 1), max (cappedActualLoad M z b-1) 0
  let L : ℝ := C*(2:ℝ)^R*Real.exp (∑ p ∈ P, (1:ℝ)/v p)/(1/4:ℝ)^2
  have Y0 : 0 ≤ Y := sum_nonneg (fun _ _ => le_max_right _ _)
  have rare := capped_source_rare_pool_mass M U E (by omega) um
  have counts := transfer A range lower s R T P Q z σ θ sp tp price pr src
  refine (counts ?_).trans ?_
  · intro b hb
    let B := cappedActualExternalAtoms M U b
    let S := B.filter (fun a => θ < w a)
    let K := B \ S
    let h := slowActualProfile U b
    let cs := cappedActualLoad M z h
    obtain ⟨sP,rank,hlt,kne,umin,cases⟩ := inputs b hb
    have sb : S ⊆ B := filter_subset _ _
    have kb : K ⊆ B := sdiff_subset
    have ba : B ⊆ cappedActualAtoms M b := filter_subset _ _
    have both : S ∪ K ⊆ B := union_subset sb kb
    have bw := src hb
    have bp := (mem_Ioc.mp bw).1
    have prof := slowActualProfile_spec U b bp
    have base : b ∈ cappedActualExactBank 0 M h U := by
      refine mem_filter.mpr ⟨bw,prof.2.1,?_,prof.2.2.2⟩
      by_contra hn
      obtain ⟨p,pp,ph,pq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
      exact prof.2.2.2 p (prof.2.2.1 p pp ph) pq
    have out (i : ℕ × ℕ) (hi : i ∈ B) : U < i.1 ∧ ¬i.1 ∣ h := by
      have gt := (mem_filter.mp hi).2
      have pp := (mem_filter.mp ((mem_cappedActualAtoms M b i).mp (ba hi)).1).2
      exact ⟨gt,fun pd => (not_le_of_gt gt)
        (Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp (prof.2.2.1 _ pp pd)).1))⟩
    have extPool := capped_actual_external_atoms_subset_pool M U b bw
    have rareLabel (a : ℕ × ℕ) (ha : a ∈ B) (r : a.1 ∈ E ∨ a.2 ≠ 1) : a ∈ Q :=
      mem_filter.mpr ⟨extPool ha,r⟩
    have wrap (D : Finset (ℕ × ℕ)) (q g a : ℕ × ℕ)
        (ds : D ⊆ S) (hq : q ∈ D)
        (ld : 1+σ ≤ cs+D.sum w)
        (geom : h*U^4200*(D.prod v)^2 ≤ M*v q)
        (bk : b ∈ cappedActualExactBank 0 M (h*D.prod v) U)
        (gQ : g ∈ Q) (ag : a ≠ g)
        (ats : insert a ({g} : Finset (ℕ × ℕ)) ⊆ cappedActualAtoms M b)
        (ext : ∀ j ∈ insert a ({g} : Finset (ℕ × ℕ)), U < j.1 ∧ ¬j.1 ∣ h*D.prod v) :
        ∃ (D : Finset (ℕ × ℕ)) (q : ℕ × ℕ),
          D ⊆ B ∧ D ⊆ P ∧ q ∈ D ∧ 1+σ ≤ cs+D.sum w ∧
          (∀ a ∈ D, θ ≤ w a) ∧ h*U^4200*(D.prod v)^2 ≤ M*v q ∧
          b ∈ cappedActualExactBank 0 M (h*D.prod v) U ∧
          (∃ J ∈ Q.powersetCard 1, ∃ a : ℕ × ℕ, a ∉ J ∧
            insert a J ⊆ cappedActualAtoms M b ∧
            (∀ e ∈ insert a J, U < e.1 ∧ ¬e.1 ∣ h*D.prod v)) ∧ D.card ≤ R := by
      refine ⟨D,q,ds.trans sb,ds.trans sP,hq,ld,
        (fun i hi => (mem_filter.mp (ds hi)).2.le),geom,bk,?_,(card_le_card ds).trans rank⟩
      exact ⟨{g},mem_powersetCard.mpr ⟨singleton_subset_iff.mpr gQ,card_singleton g⟩,
        a,by simpa only [mem_singleton] using ag,ats,ext⟩
    refine ⟨hlt,?_⟩
    rcases cases with case₁|case₂
    · obtain ⟨e,f,he,hf,ef,er,fr,ov⟩ := case₁
      have ds : Disjoint S K := disjoint_left.mpr (fun _ x y => (mem_sdiff.mp y).2 x)
      have cs0 : 0 ≤ cs :=
        sum_nonneg (fun p pp => le_min (mul_nonneg (price p pp) (Nat.cast_nonneg _)) (by norm_num))
      obtain ⟨D,q,g,a,dS,qd,_,ld,geom,bk,ga,ag,ats,ext⟩ :=
        capped_actual_two_rare_anchor M U h b S K e f z cs σ (U^4200)
          prof.1 base (sb.trans ba) (kb.trans ba) (fun j hj => out j (both hj))
          ds kne he hf ef umin cs0 ov
      have gQ : g ∈ Q := by
        rcases ga with eq|eq
        · rw [eq]; exact rareLabel e (sb he) er
        · rw [eq]; exact rareLabel f (sb hf) fr
      exact wrap D q g a dS qd ld geom bk gQ ag ats ext
    · obtain ⟨e,D,q,he,er,ds,hq,regular,ld,geom⟩ := case₂
      obtain ⟨a,ak⟩ := kne
      have an : a ∉ S := (mem_sdiff.mp ak).2
      have ag : a ≠ e := fun eq => an (eq ▸ he)
      have en : e ∉ D := fun ed => er.elim (regular e ed).1 (fun ne => ne (regular e ed).2)
      have pair : insert a ({e} : Finset (ℕ × ℕ)) ⊆ B :=
        insert_subset_iff.mpr ⟨kb ak,singleton_subset_iff.mpr (sb he)⟩
      have all := union_subset (ds.trans sb) pair
      have both := capped_actual_rare_outside_regular_anchor M U h b D e a prof.1 base
        (all.trans ba) (fun j hj => out j (all hj)) en (fun ad => an (ds ad))
      exact wrap D q e a ds hq ld geom both.1 (rareLabel e (sb he) er) ag
        (pair.trans ba) both.2
  · change C*(∑ e ∈ Q, 1/(v e:ℝ))*L*((1+σ)/σ)/θ*Y ≤ C*μ*L*((1+σ)/σ)/θ*Y
    gcongr

open Real

/-- A fixed power of the adaptive logarithmic scale is negligible
compared with B, uniformly over the source finset. -/
theorem capped_actual_adaptive_ell_power_over_B (a K ε : ℝ)
    (Kp : 0 < K) (ep : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      let B := cappedAdaptiveB M A
      let ell := cappedAdaptiveEll M A
      K*ell^a/B ≤ ε := by
  have dt : Tendsto (fun M : ℕ => log (log (M:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N,hn⟩ := eventually_atTop.mp
    ((isLittleO_log_rpow_rpow_atTop a (show (0:ℝ)<1 by norm_num)).bound
      (div_pos ep Kp))
  filter_upwards [dt.eventually_ge_atTop (max N (1:ℝ))] with M hg
  intro A B ell
  have Dg := hg.trans (le_max_right (cappedAdaptiveT M A) _)
  have bp : 0 < B := zero_lt_one.trans_le ((le_max_right N (1:ℝ)).trans Dg)
  have est := hn B ((le_max_left N (1:ℝ)).trans Dg)
  have est' : ell^a ≤ (ε/K)*B := by
    change ‖ell^a‖ ≤ (ε/K)*‖B^(1:ℝ)‖ at est
    rw [rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos bp] at est
    exact (le_abs_self _).trans est
  apply (div_le_iff₀ bp).mpr
  calc
    _ ≤ K*(ε/K*B) := mul_le_mul_of_nonneg_left est' Kp.le
    _ = ε*B := by field_simp [Kp.ne']


/-- §8 bound with the actual reciprocal-mass, rank, price, and hinge
scales inserted. No uniformity in the fixed source overload margin is assumed. -/
theorem capped_actual_rare_price_normalize (ell B C D H X σ θ μ p Q : ℝ)
    (R : ℕ) (rows : Finset ℕ) (Z : ℕ → ℝ)
    (ell1 : 1 ≤ ell) (Bp : 0 < B) (Cp : 0 < C) (Dp : 0 < D) (Hp : 0 ≤ H)
    (rp : (R:ℝ) ≤ D*Real.log ell)
    (sp : 0 < σ) (tp : 0 < θ) (inv : θ⁻¹ ≤ ell^2)
    (μ0 : 0 ≤ μ) (μb : μ ≤ 6*ell^4/B)
    (mub : p ≤ Real.log 8+2*Real.log ell+10/Real.log 2+2)
    (x0 : 0 ≤ X) (q0 : 0 ≤ Q) (qb : Q ≤ H*X*ell)
    (zt : ∀ b ∈ rows, Z b ≤ D*ell)
    (count : (rows.card:ℝ) ≤ ((C*μ)*(C*(2:ℝ)^R*Real.exp p/(1/4:ℝ)^2)*
      ((1+σ)/σ)/θ)*Q) :
    (∑ b ∈ rows, Z b) ≤
      ((C*6*(C*Real.exp (Real.log 8+10/Real.log 2+2)/(1/4:ℝ)^2)*
        ((1+σ)/σ)*H*D)*ell^(D*Real.log 2+10)/B)*X := by
  have ep : 0 < ell := lt_of_lt_of_le zero_lt_one ell1
  have log2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have pwr : (2:ℝ)^R ≤ ell^(D*Real.log 2) := by
    calc
      _ = Real.exp ((R:ℝ)*Real.log 2) := by
        rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
      _ ≤ Real.exp ((D*Real.log 2)*Real.log ell) := by
        apply Real.exp_le_exp.mpr
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right rp log2
      _ = _ := by rw [Real.rpow_def_of_pos ep,mul_comm]
  have expb : Real.exp p ≤ Real.exp (Real.log 8+10/Real.log 2+2)*ell^2 := by
    apply (Real.exp_le_exp.mpr mub).trans_eq
    rw [show Real.log 8+2*Real.log ell+10/Real.log 2+2 =
        Real.log 8+10/Real.log 2+2+2*Real.log ell by ring,
      Real.exp_add,show (2:ℝ) = (2:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log ep]
  have co : (C*μ)*(C*(2:ℝ)^R*Real.exp p/(1/4:ℝ)^2)*((1+σ)/σ)/θ*Q ≤
      (C*(6*ell^4/B))*(C*ell^(D*Real.log 2)*
      (Real.exp (Real.log 8+10/Real.log 2+2)*ell^2)/(1/4:ℝ)^2)*
      ((1+σ)/σ)*ell^2*(H*X*ell) := by
    rw [div_eq_mul_inv (a := (C*μ)*(C*(2:ℝ)^R*Real.exp p/(1/4:ℝ)^2)*((1+σ)/σ))]
    gcongr
  calc
    _ ≤ (rows.card:ℝ)*(D*ell) := by
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum zt
    _ ≤ _ := (mul_le_mul_of_nonneg_right (count.trans co) (by positivity)).trans_eq (by
      have powEq : ell^(D*Real.log 2+10) = ell^(D*Real.log 2)*ell^10 := by
        rw [Real.rpow_add ep,show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast]
      rw [powEq]
      ring)

/- §8 eventual removal of the two bad rare-factor classes, with the
prior §7 product, significant-rank and full-price controls recorded as
row hypotheses. E is the same rare prefix set whose mass is quantitative. -/
theorem capped_actual_eventually_rare_exclusion_price (D H σ ε : ℝ)
    (dp : 0 < D) (hp : 0 < H) (sp : 0 < σ) (ep : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A T : Finset ℕ) (E : Finset ℕ) (z : ℕ → ℝ),
      A ⊆ window 0 M → A.Nonempty →
      (∀ p ∈ primesTo M, 0 ≤ z p ∧ z p ≤ 1) →
      0 ≤ objective A (window s M) (cappedActualLoad M z) →
      cappedAdaptiveT M A ≤ (3/10:ℝ)*Real.log (M:ℝ) →
      (60:ℝ)^2*(Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      let U := cappedAdaptiveU M A
      let B := cappedAdaptiveB M A
      let ell := cappedAdaptiveEll M A
      let κ := cappedAdaptiveKappa M A
      T ⊆ A → (∑ e ∈ E, 1/(e:ℝ)) ≤ 5*ell^4/B →
      (∀ b ∈ T, cappedActualLoad M z b ≤ D*ell) →
      (∑ b ∈ (window s M).filter (fun b => cappedActualLoad M z (slowActualProfile U b) < 1),
          max (cappedActualLoad M z b-1) 0) ≤ H*(A.card:ℝ)*ell →
      (∀ b ∈ T,
        let S := (cappedActualExternalAtoms M U b).filter (fun a => κ < cappedActualAtomPrice z a)
        let K := cappedActualExternalAtoms M U b \ S
        let h := slowActualProfile U b
        let w := cappedActualAtomPrice z
        let cs := cappedActualLoad M z h
        (S.card:ℝ) ≤ D*Real.log ell ∧ cs < 1 ∧ K.Nonempty ∧
        U^4200 ≤ K.prod cappedActualAtomValue ∧
        ((∃ (e f : ℕ × ℕ), e ∈ S ∧ f ∈ S ∧ e ≠ f ∧
            (e.1 ∈ E ∨ e.2 ≠ 1) ∧ (f.1 ∈ E ∨ f.2 ≠ 1) ∧
            2+2*σ ≤ cs+S.sum w) ∨
          ∃ (e : ℕ × ℕ) (D : Finset (ℕ × ℕ)) (q : ℕ × ℕ),
            e ∈ S ∧ (e.1 ∈ E ∨ e.2 ≠ 1) ∧ D ⊆ S ∧ q ∈ D ∧
            (∀ a ∈ D, a.1 ∉ E ∧ a.2 = 1) ∧
            1+σ ≤ cs+D.sum w ∧
            h*U^4200*(D.prod cappedActualAtomValue)^2 ≤ M*cappedActualAtomValue q)) →
      (∑ b ∈ T, cappedActualLoad M z b) ≤ ε*(A.card:ℝ) := by
  classical
  let C := 72*Real.exp (1+Real.log 4/Real.log 2-Real.log (Real.log 2)+2/Real.log 2)
  let K := C*6*(C*Real.exp (Real.log 8+10/Real.log 2+2)/(1/4:ℝ)^2)*((1+σ)/σ)*H*D
  have Cp : 0 < C := by dsimp [C]; positivity
  have Kp : 0 < K := by dsimp [K]; positivity
  have Lt : Tendsto (fun M : ℕ => Real.log (M:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have Dt := Real.tendsto_log_atTop.comp Lt
  filter_upwards [capped_actual_rare_exclusion_credit,capped_actual_adaptive_significant_pool_mass,
    capped_actual_adaptive_lower_scales 60 (by norm_num),capped_actual_adaptive_scales,
    capped_actual_adaptive_bank_geometry,capped_actual_adaptive_V_budget 1 (by norm_num),Lt.eventually_ge_atTop (2:ℝ),Dt.eventually_ge_atTop 20,
    capped_actual_adaptive_ell_power_over_B (D*Real.log 2+10) K ε Kp ep]
      with M credit mass lowScale scales geo vol L2 D20 small
  intro s A T E z src ne pr good high low U B ell κ sub Em Zb hinge bad
  change 20 ≤ Real.log (Real.log (M:ℝ)) at D20
  let P := cappedSourceSignificantPool M U κ z
  let R := ⌊D*Real.log ell⌋₊
  let Y : ℝ := ∑ b ∈ (window s M).filter (fun b =>
    cappedActualLoad M z (slowActualProfile U b) < 1), max (cappedActualLoad M z b-1) 0
  let μ : ℝ := (∑ e ∈ E, 1/(e:ℝ))+1/(U:ℝ)
  let mP : ℝ := ∑ p ∈ P, 1/(cappedActualAtomValue p:ℝ)
  have fine : (Real.log (Real.log (Real.log (M:ℝ))))^2 ≤ cappedAdaptiveT M A :=
    by nlinarith only [low,sq_nonneg (Real.log (Real.log (Real.log (M:ℝ))))]
  have Lp : 0<Real.log (M:ℝ) := by linarith
  have Bp : 0 < B := (by linarith only [D20] : 0 < Real.log (Real.log (M:ℝ))).trans_le (le_max_right _ _)
  have ell1 : 1 ≤ ell := by
    have := (geo A high fine (cappedAdaptivePZero M A) le_rfl).2.2.1
    linarith only [this]
  have ellp : 0 < ell := zero_lt_one.trans_le ell1
  have ⟨f60,κlo,_⟩ := lowScale A low
  have Fp : 0 < cappedAdaptiveF M A := by linarith only [f60]
  have κp : 0 < κ := one_div_pos.mpr (mul_pos ellp Fp)
  have inv : κ⁻¹ ≤ ell^2 := by
    change (1/(ell*cappedAdaptiveF M A))⁻¹ ≤ ell^2
    rw [one_div, inv_inv, pow_two]
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) ellp.le
  have rank : (R:ℝ) ≤ D*Real.log ell := Nat.floor_le (mul_nonneg dp.le (Real.log_nonneg ell1))
  have Upos : (0:ℝ) < U := by
    have hu := (geo A high fine (cappedAdaptivePZero M A) le_rfl).1
    exact_mod_cast (show 0<U by omega)
  have Bl : B ≤ Real.log (M:ℝ) := by
    exact max_le (high.trans (show (3/10:ℝ)*Real.log (M:ℝ) ≤ Real.log (M:ℝ) by linarith))
      (by linarith [Real.log_le_sub_one_of_pos Lp])
  have UB : B ≤ (U:ℝ) := by
    have sc := (scales A high).1
    have fl := (Nat.lt_floor_add_one (Real.exp (cappedAdaptiveV M A))).le
    change Real.exp (cappedAdaptiveV M A) ≤ (U:ℝ)+1 at fl
    exact Bl.trans (by nlinarith only [sc,fl,L2,sq_nonneg (Real.log (M:ℝ)-2)])
  have Um : U ≤ M := by
    have mpos : (0:ℝ) < M := Nat.cast_pos.mpr (by have := ne; obtain ⟨a,ha⟩ := this; have := mem_Ioc.mp (src ha); omega)
    have vl : cappedAdaptiveV M A ≤ Real.log (M:ℝ) := (div_le_one Lp).mp (vol A high)
    have h := (Nat.floor_le (Real.exp_pos (cappedAdaptiveV M A)).le).trans (Real.exp_le_exp.mpr vl)
    rw [Real.exp_log mpos] at h
    exact_mod_cast h
  have mb : μ ≤ 6*ell^4/B := by
    have b := one_div_le_one_div_of_le Bp UB
    have e4 : 1 ≤ ell^4 := one_le_pow₀ ell1
    have p : 1/B ≤ ell^4/B := div_le_div_of_nonneg_right e4 Bp.le
    dsimp [μ]
    exact (add_le_add Em (b.trans p)).trans_eq (by ring)
  have pool (a : ℕ × ℕ) (ha : a ∈ P) : a.1 ∈ primesTo M ∧ U < a.1 ∧ 0 < a.2 := by
    obtain ⟨aM,wide,jp,_⟩ := (capped_source_external_pool_mem M U a).mp (mem_filter.mp ha).1
    exact ⟨aM,wide,jp⟩
  have counts := credit A high fine s R T P E z σ κ sp κp (fun p pp => (pr p pp).1)
    pool (sub.trans src) (by
      intro b hb
      obtain ⟨rr,other⟩ := bad b hb
      refine ⟨?_,(Nat.le_floor rr),other⟩
      intro a ha
      exact mem_filter.mpr ⟨capped_actual_external_atoms_subset_pool M U b (src (sub hb))
        (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩) Um
  have est := capped_actual_rare_price_normalize ell B C D H (A.card:ℝ) σ κ μ mP Y R T
    (cappedActualLoad M z) ell1 Bp Cp dp hp.le rank sp κp inv
    (by dsimp [μ]; positivity) mb (mass s A z src ne pr good high low)
    (by positivity) (sum_nonneg (fun _ _ => le_max_right _ _)) hinge Zb counts
  exact est.trans (mul_le_mul_of_nonneg_right (small A) (by positivity))

end Erdos708
