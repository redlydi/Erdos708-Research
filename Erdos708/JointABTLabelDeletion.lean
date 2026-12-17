import Erdos708.JointABTGlobalMecke

namespace Erdos708
open Set
open scoped ENNReal
noncomputable section

def ABTActiveLabel {ι X : Type*} (q : ι → ABTChart X) :=
  {p : ι × ℕ // p.2 < (q p.1).1}

def abtActivePoint {ι X : Type*} {q : ι → ABTChart X} (p : ABTActiveLabel q) : X :=
  (q p.val.1).2 ⟨p.val.2,p.property⟩

abbrev abtUpdFull {ι X : Type*} [DecidableEq ι] (q : ι → ABTChart X) (k : ι)
    (n : ℕ) (z : Fin (n+1) → X) : ι → ABTChart X :=
  Function.update q k ⟨n+1,z⟩

abbrev abtUpdDelete {ι X : Type*} [DecidableEq ι] (q : ι → ABTChart X) (k : ι)
    (n : ℕ) (z : Fin (n+1) → X) (j : Fin (n+1)) : ι → ABTChart X :=
  Function.update q k ⟨n,fun i => z (j.succAbove i)⟩

def abtDeleteLabelEmbedding {ι X : Type*} [DecidableEq ι] (q : ι → ABTChart X) (k : ι)
    (n : ℕ) (z : Fin (n+1) → X) (j : Fin (n+1)) :
    ABTActiveLabel (abtUpdDelete q k n z j) → ABTActiveLabel (abtUpdFull q k n z) := fun p =>
  if h : p.val.1 = k then
    let i : Fin n := ⟨p.val.2, by
      have hh := p.property
      change p.val.2 < (Function.update q k (⟨n,fun i => z (j.succAbove i)⟩ : ABTChart X) p.val.1).1 at hh
      rw [h,Function.update_self] at hh
      exact hh⟩
    ⟨(k,(j.succAbove i).val),by simpa [abtUpdFull] using (j.succAbove i).isLt⟩
  else
    ⟨p.val,by simpa [abtUpdFull,Function.update_of_ne h] using
      (show p.val.2 < (q p.val.1).1 from by simpa [abtUpdDelete,Function.update_of_ne h] using p.property)⟩

def abtChartGet? {X : Type*} (z : ABTChart X) (v : ℕ) : Option X :=
  if h : v < z.1 then some (z.2 ⟨v,h⟩) else none

theorem abt_active_point_lookup {ι X : Type*} {q : ι → ABTChart X} (p : ABTActiveLabel q) :
    some (abtActivePoint p) = abtChartGet? (q p.val.1) p.val.2 := by
  unfold abtChartGet? abtActivePoint
  rw [dif_pos p.property]

theorem abt_delete_label_point {ι X : Type*} [DecidableEq ι] (q : ι → ABTChart X) (k : ι)
    (n : ℕ) (z : Fin (n+1) → X) (j : Fin (n+1))
    (p : ABTActiveLabel (abtUpdDelete q k n z j)) :
    abtActivePoint (abtDeleteLabelEmbedding q k n z j p) = abtActivePoint p := by
  rcases p with ⟨⟨a,b⟩,hb⟩
  by_cases h : a=k
  · subst a
    let i : Fin n := ⟨b,by simpa [abtUpdDelete] using hb⟩
    have H : abtDeleteLabelEmbedding q k n z j ⟨(k,b),hb⟩ =
        ⟨(k,(j.succAbove i).val),by simpa [abtUpdFull] using (j.succAbove i).isLt⟩ := by
      unfold abtDeleteLabelEmbedding
      rw [dif_pos (show k=k from rfl)]
    apply Option.some.inj
    rw [H,abt_active_point_lookup,abt_active_point_lookup]
    change abtChartGet? (Function.update q k ⟨n+1,z⟩ k) (j.succAbove i).val =
      abtChartGet? (Function.update q k ⟨n,fun i => z (j.succAbove i)⟩ k) b
    rw [Function.update_self,Function.update_self]
    unfold abtChartGet?
    rw [dif_pos (j.succAbove i).isLt,dif_pos i.isLt]
  · have H : abtDeleteLabelEmbedding q k n z j ⟨(a,b),hb⟩ =
        ⟨(a,b),by
          have b0 : b < (q a).1 := by simpa [abtUpdDelete,Function.update_of_ne h] using hb
          simpa [abtUpdFull,Function.update_of_ne h] using b0⟩ := by
      unfold abtDeleteLabelEmbedding
      rw [dif_neg h]
    apply Option.some.inj
    rw [H,abt_active_point_lookup,abt_active_point_lookup]
    change abtChartGet? (Function.update q k ⟨n+1,z⟩ a) b =
      abtChartGet? (Function.update q k ⟨n,fun i => z (j.succAbove i)⟩ a) b
    rw [Function.update_of_ne h,Function.update_of_ne h]

theorem abt_delete_label_injective {ι X : Type*} [DecidableEq ι] (q : ι → ABTChart X)
    (k : ι) (n : ℕ) (z : Fin (n+1) → X) (j : Fin (n+1)) :
    Function.Injective (abtDeleteLabelEmbedding q k n z j) := by
  intro p v he
  rcases p with ⟨⟨a,b⟩,hb⟩
  rcases v with ⟨⟨c,d⟩,hd⟩
  have E := congrArg Subtype.val he
  by_cases ha : a=k <;> by_cases hc : c=k
  · subst a; subst c
    have H := congrArg Prod.snd E
    simp [abtDeleteLabelEmbedding] at H
    have h := Fin.succAbove_right_injective (p:=j) (Fin.ext H)
    exact Subtype.ext (Prod.ext rfl (congrArg Fin.val h))
  · subst a
    exact False.elim (hc (by simpa [abtDeleteLabelEmbedding,hc] using (congrArg Prod.fst E).symm))
  · subst c
    exact False.elim (ha (by simpa [abtDeleteLabelEmbedding,ha] using congrArg Prod.fst E))
  · exact Subtype.ext (by simpa [abtDeleteLabelEmbedding,ha,hc] using E)

theorem abt_delete_label_range {ι X : Type*} [DecidableEq ι] (q : ι → ABTChart X)
    (k : ι) (n : ℕ) (z : Fin (n+1) → X) (j : Fin (n+1))
    (p : ABTActiveLabel (abtUpdFull q k n z)) :
    p ∈ Set.range (abtDeleteLabelEmbedding q k n z j) ↔ p.val ≠ (k,j.val) := by
  constructor
  · rintro ⟨v,rfl⟩
    rcases v with ⟨⟨a,b⟩,hb⟩
    by_cases h : a=k
    · subst a
      intro hh
      have E := congrArg Prod.snd hh
      simp only [abtDeleteLabelEmbedding,dif_pos rfl] at E
      exact Fin.succAbove_ne j _ (Fin.ext E)
    · intro hh
      exact h (by simpa [abtDeleteLabelEmbedding,h] using congrArg Prod.fst hh)
  · intro hn
    rcases p with ⟨⟨a,b⟩,hb⟩
    by_cases h : a=k
    · subst a
      let x : Fin (n+1) := ⟨b,by simpa [abtUpdFull] using hb⟩
      have hx : x≠j := fun e => hn (Prod.ext rfl (congrArg Fin.val e))
      obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq hx
      refine ⟨⟨(k,i.val),by simpa [abtUpdDelete] using i.isLt⟩,Subtype.ext ?_⟩
      simp only [abtDeleteLabelEmbedding,dif_pos rfl]
      exact Prod.ext rfl (congrArg Fin.val hi)
    · have hp : b < (q a).1 := by simpa [abtUpdFull,Function.update_of_ne h] using hb
      exact ⟨⟨(a,b),by simpa [abtUpdDelete,Function.update_of_ne h] using hp⟩,
        Subtype.ext (by simp [abtDeleteLabelEmbedding,h])⟩


def abtDeletedInitialLabel {ι X : Type*} [DecidableEq ι] (q : ι → ABTChart X)
    (k : ι) (n : ℕ) (z : Fin (n+1) → X) (j : Fin (n+1)) :
    ABTActiveLabel (abtUpdFull q k n z) :=
  ⟨(k,j.val),by simpa [abtUpdFull] using j.isLt⟩

theorem abt_composite_delete_range {ι X : Type*} [DecidableEq ι]
    (o q : ι → ABTChart X) (k : ι) (n : ℕ) (z : Fin (n+1) → X) (j : Fin (n+1))
    (e : ABTActiveLabel (abtUpdFull q k n z) → ABTActiveLabel o) (ei : Function.Injective e)
    (S : Set (ABTActiveLabel o)) (er : Set.range e = Sᶜ) :
    Set.range (e ∘ abtDeleteLabelEmbedding q k n z j) =
      (insert (e (abtDeletedInitialLabel q k n z j)) S)ᶜ := by
  ext p
  constructor
  · rintro ⟨a,rfl⟩
    change e (abtDeleteLabelEmbedding q k n z j a) ∉ _
    intro hh
    rcases Set.mem_insert_iff.mp hh with eq|hin
    · have eq' := ei eq
      have hh := (abt_delete_label_range q k n z j _).mp ⟨a,rfl⟩
      exact hh (congrArg Subtype.val eq')
    · have m : e (abtDeleteLabelEmbedding q k n z j a) ∈ Sᶜ := by
        rw [← er]
        exact ⟨_,rfl⟩
      exact m hin
  · intro hn
    have hs : p ∈ Sᶜ := fun hin => hn (Set.mem_insert_of_mem _ hin)
    rw [← er] at hs
    obtain ⟨v,rfl⟩ := hs
    have nval : v.val ≠ (k,j.val) := by
      intro eq
      have h := congrArg e (Subtype.ext eq : v = abtDeletedInitialLabel q k n z j)
      exact hn (Set.mem_insert_iff.mpr (Or.inl h))
    obtain ⟨w,hw⟩ := (abt_delete_label_range q k n z j v).mpr nval
    exact ⟨w,congrArg e hw⟩

theorem abt_original_label_no_void {ι X : Type*} {o q : ι → ABTChart X}
    (S : Set (ABTActiveLabel o))
    (e : ABTActiveLabel q → ABTActiveLabel o)
    (er : Set.range e = Sᶜ) (ep : ∀ a, abtActivePoint (e a) = abtActivePoint a)
    (W : Set X) :
    (∀ a : ABTActiveLabel q, abtActivePoint a ∉ W) ↔
      ∀ p : ABTActiveLabel o, p ∉ S → abtActivePoint p ∉ W := by
  constructor
  · intro h p hp
    have he : p ∈ Set.range e := by rw [er]; exact hp
    obtain ⟨a,rfl⟩ := he
    rw [ep]
    exact h a
  · intro h a
    have he : e a ∈ Sᶜ := by rw [←er]; exact ⟨a,rfl⟩
    simpa only [ep] using h (e a) he

theorem abt_updated_delete_sum {ι X : Type*} [DecidableEq ι] (q : ι → ABTChart X)
    (k : ι) (n : ℕ) (z : Fin (n+1) → X)
    (F : X × (ι → ABTChart X) → ℝ≥0∞) :
    abtGlobalDeleteSum k F (abtUpdFull q k n z) =
      ∑ i : Fin (n+1), F (z i,abtUpdDelete q k n z i) := by
  unfold abtGlobalDeleteSum
  change abtChartDeleteSum _ (Function.update q k ⟨n+1,z⟩ k) = _
  rw [Function.update_self]
  simp [abtChartDeleteSum,abtUpdFull,abtUpdDelete,Function.update_idem]


inductive ABTDeletionPath {ι X : Type*} [DecidableEq ι] :
    ℕ → (ι → ABTChart X) → (ι → ABTChart X) → Prop
  | nil (q) : ABTDeletionPath 0 q q
  | cons {r q q'} (k : ι) (n : ℕ) (z : Fin (n+1) → X) (j : Fin (n+1)) :
      ABTDeletionPath r (abtUpdDelete q k n z j) q' →
      ABTDeletionPath (r+1) (abtUpdFull q k n z) q'

theorem abt_deletion_path_ownership {ι X : Type*} [DecidableEq ι]
    {r : ℕ} {q q' : ι → ABTChart X} (path : ABTDeletionPath r q q')
    (o : ι → ABTChart X) (S : Finset (ABTActiveLabel o))
    (e : ABTActiveLabel q → ABTActiveLabel o) (ei : Function.Injective e)
    (er : Set.range e = (↑S : Set (ABTActiveLabel o))ᶜ)
    (ep : ∀ a, abtActivePoint (e a) = abtActivePoint a) :
    ∃ (T : Finset (ABTActiveLabel o)) (f : ABTActiveLabel q' → ABTActiveLabel o),
      S ⊆ T ∧ T.card = S.card+r ∧ Function.Injective f ∧
      Set.range f = (↑T : Set (ABTActiveLabel o))ᶜ ∧
      ∀ a, abtActivePoint (f a) = abtActivePoint a := by
  classical
  induction path generalizing S with
  | nil =>
    exact ⟨S,e,Finset.Subset.rfl,by simp,ei,er,ep⟩
  | @cons r q q' k n z j path ih =>
    let a := e (abtDeletedInitialLabel q k n z j)
    let S' := insert a S
    let e' := e ∘ abtDeleteLabelEmbedding q k n z j
    have old : a ∉ S := by
      have hh : a ∈ Set.range e := ⟨_,rfl⟩
      rw [er] at hh
      exact hh
    have er' : Set.range e' = (↑S' : Set (ABTActiveLabel o))ᶜ := by
      simpa only [S',Finset.coe_insert] using
        abt_composite_delete_range o q k n z j e ei S er
    obtain ⟨T,f,sub,card,inj,ran,point⟩ := ih S' e'
      (ei.comp (abt_delete_label_injective q k n z j)) er' (fun a =>
        (ep _).trans (abt_delete_label_point q k n z j a))
    have sc : S'.card = S.card+1 := Finset.card_insert_of_not_mem old
    exact ⟨T,f,(Finset.subset_insert _ _).trans sub,by omega,inj,ran,point⟩

theorem abt_deletion_path_no_void {ι X : Type*} [DecidableEq ι]
    {r : ℕ} {q q' : ι → ABTChart X} (path : ABTDeletionPath r q q') :
    ∃ T : Finset (ABTActiveLabel q), T.card = r ∧
      ∀ W : Set X, (∀ a : ABTActiveLabel q', abtActivePoint a ∉ W) ↔
        ∀ p : ABTActiveLabel q, p ∉ T → abtActivePoint p ∉ W := by
  obtain ⟨T,f,_,card,_,ran,point⟩ := abt_deletion_path_ownership path q ∅ id
    Function.injective_id (by simp) (fun _ => rfl)
  exact ⟨T,by simpa using card,fun W => abt_original_label_no_void T f ran point W⟩

end
end Erdos708
