import Erdos708.FiniteLocalLemma
import Mathlib.Data.Fintype.Pi

namespace Erdos708
open Finset

abbrev edgeMeets {ι : Type*} (e f : ι×ι) : Prop :=
  e.1=f.1 ∨ e.1=f.2 ∨ e.2=f.1 ∨ e.2=f.2

set_option maxHeartbeats 1000000 in
/-- Finite independent list assignment, with an actual product sample
space. Each event concerns two coordinates. Coordinate recombination
proves independence from simultaneous avoidance of all disjoint edges. -/
theorem independent_list_local_lemma {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (V : ι → Finset β) (J : Finset (ι×ι))
    (ne : ∀ i,(V i).Nonempty)
    (distinct : ∀ e∈J,e.1≠e.2)
    (p : ι×ι → ℝ)
    (risk : ∀ e∈J,0≤p e ∧ p e≤1/4)
    (ratio : ∀ e∈J,((V e.1∩V e.2).card:ℝ) ≤
      p e*((V e.1).card:ℝ)*(V e.2).card)
    (localBudget : ∀ e∈J,∑ f∈J.filter (edgeMeets e),p f≤1/4) :
    ∃ a : ι→β,(∀ i,a i∈V i) ∧ ∀ e∈J,a e.1≠a e.2 := by
  classical
  let Ω := ∀ i : ι, {b // b∈V i}
  letI : Fintype Ω := inferInstanceAs (Fintype (∀ i : ι, {b // b∈V i}))
  let X : Finset Ω := univ
  let bad : (ι×ι)→Ω→Prop := fun e a=>(a e.1).val=(a e.2).val
  let N := fun e=>J.filter (edgeMeets e)
  have memBad (U : Finset (ι×ι)) (e : ι×ι) (w : Ω) :
      w∈badAmong X bad U e ↔ w∈avoidEvents X bad U ∧ bad e w := by
    simp only [badAmong, mem_filter]
  have memAvoid (U : Finset (ι×ι)) (w : Ω) :
      w∈avoidEvents X bad U ↔ w∈X ∧ ∀ g∈U, ¬bad g w := by
    simp only [avoidEvents, mem_filter]
  have xn : X.Nonempty := by
    choose a ha using ne
    exact ⟨fun i=>⟨a i,ha i⟩,mem_univ _⟩
  have cap (e : ι×ι) (he : e∈J) :
      ((badAmong X bad ∅ e).card:ℝ)≤p e*X.card := by
    let D := badAmong X bad ∅ e
    let C : Finset ({b // b∈V e.1} × {b // b∈V e.2}) :=
      (univ : Finset {b // b∈V e.1}) ×ˢ (univ : Finset {b // b∈V e.2})
    let f : Ω × ({b // b∈V e.1} × {b // b∈V e.2}) → Ω×β :=
      fun w=>(Function.update (Function.update w.1 e.1 w.2.1) e.2 w.2.2,
        (w.1 e.1).val)
    have hin : ∀ w∈D×ˢC,f w∈X×ˢ(V e.1∩V e.2) := by
      intro w hw
      have h := ((memBad ∅ e w.1).mp (mem_product.mp hw).1).2
      change (w.1 e.1).val=(w.1 e.2).val at h
      have hm : (w.1 e.1).val∈V e.2 := by
        rw [h]
        exact (w.1 e.2).property
      exact mem_product.mpr ⟨mem_univ _,mem_inter.mpr
        ⟨(w.1 e.1).property,hm⟩⟩
    have inj : Set.InjOn f (↑(D×ˢC) : Set _) := by
      intro w hw z hz eq
      have h1 := congrArg Prod.fst eq
      have h2 := congrArg Prod.snd eq
      change (w.1 e.1).val=(z.1 e.1).val at h2
      have wb := ((memBad ∅ e w.1).mp (mem_product.mp hw).1).2
      have zb := ((memBad ∅ e z.1).mp (mem_product.mp hz).1).2
      change (w.1 e.1).val=(w.1 e.2).val at wb
      change (z.1 e.1).val=(z.1 e.2).val at zb
      have same : w.1=z.1 := by
        funext i
        by_cases i1 : i=e.1
        · subst i
          exact Subtype.ext h2
        by_cases i2 : i=e.2
        · subst i
          exact Subtype.ext (wb.symm.trans (h2.trans zb))
        · have h := congrFun h1 i
          simpa [f,Function.update_of_ne i2,Function.update_of_ne i1] using h
      apply Prod.ext same
      apply Prod.ext
      · have h := congrFun h1 e.1
        simpa [f,Function.update_of_ne (distinct e he)] using h
      · have h := congrFun h1 e.2
        simpa [f] using h
    have le := card_le_card_of_injOn f hin inj
    rw [card_product D C,card_product X (V e.1∩V e.2)] at le
    have cc : C.card=(V e.1).card*(V e.2).card := by
      simp [C,card_product,Fintype.card_coe]
    rw [cc] at le
    have rr : (D.card:ℝ)*((V e.1).card*(V e.2).card)≤
        (X.card:ℝ)*(V e.1∩V e.2).card := by exact_mod_cast le
    have pp : 0<((V e.1).card:ℝ)*((V e.2).card:ℝ) :=
      mul_pos (by exact_mod_cast card_pos.mpr (ne e.1))
        (by exact_mod_cast card_pos.mpr (ne e.2))
    apply le_of_mul_le_mul_right _ pp
    calc
      _ ≤ (X.card:ℝ)*(V e.1∩V e.2).card := rr
      _ ≤ (X.card:ℝ)*(p e*((V e.1).card:ℝ)*(V e.2).card) :=
        mul_le_mul_of_nonneg_left (ratio e he) (by positivity)
      _ = _ := by ring
  have independence (e : ι×ι) (he : e∈J) (U : Finset (ι×ι))
      (uj : U⊆J) (eu : e∉U) (dis : Disjoint U (N e)) :
      ((badAmong X bad U e).card:ℝ)≤p e*(avoidEvents X bad U).card := by
    let D := badAmong X bad U e
    let E := badAmong X bad ∅ e
    let F := avoidEvents X bad U
    let mix : Ω→Ω→Ω := fun a b i=>if i=e.1∨i=e.2 then a i else b i
    let swap : Ω×Ω→Ω×Ω := fun w=>(mix w.1 w.2,mix w.2 w.1)
    have hin : ∀ w∈D×ˢX,swap w∈E×ˢF := by
      intro w hw
      have hD := (memBad U e w.1).mp (mem_product.mp hw).1
      have avoid := ((memAvoid U w.1).mp hD.1).2
      have hb := hD.2
      change (w.1 e.1).val=(w.1 e.2).val at hb
      apply mem_product.mpr
      constructor
      · apply (memBad ∅ e _).mpr
        refine ⟨(memAvoid ∅ _).mpr ⟨mem_univ _,by simp⟩,?_⟩
        change (mix w.1 w.2 e.1).val=(mix w.1 w.2 e.2).val
        simpa [mix] using hb
      · apply (memAvoid U _).mpr
        refine ⟨mem_univ _,?_⟩
        intro g hg
        have no : ¬edgeMeets e g := by
          intro yes
          exact (disjoint_left.mp dis hg) (mem_filter.mpr ⟨uj hg,yes⟩)
        have n1 : ¬(g.1=e.1∨g.1=e.2) := by
          intro h
          apply no
          rcases h with h|h
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr (Or.inl h.symm))
        have n2 : ¬(g.2=e.1∨g.2=e.2) := by
          intro h
          apply no
          rcases h with h|h
          · exact Or.inr (Or.inl h.symm)
          · exact Or.inr (Or.inr (Or.inr h.symm))
        have h := avoid g hg
        change ¬((mix w.2 w.1 g.1).val=(mix w.2 w.1 g.2).val)
        simpa [mix,n1,n2] using h
    have invol (w : Ω×Ω) : swap (swap w)=w := by
      apply Prod.ext <;> funext i <;> by_cases hi : i=e.1∨i=e.2 <;> simp [swap,mix,hi]
    have inj : Function.Injective swap := fun a b eq=>by
      have h := congrArg swap eq
      simpa [invol] using h
    have le := card_le_card_of_injOn swap hin inj.injOn
    rw [card_product,card_product] at le
    have lr : (D.card:ℝ)*X.card≤(E.card:ℝ)*F.card := by exact_mod_cast le
    have xp : (0:ℝ)<X.card := by exact_mod_cast card_pos.mpr xn
    apply le_of_mul_le_mul_right _ xp
    calc
      _ ≤ (E.card:ℝ)*F.card := lr
      _ ≤ (p e*X.card)*F.card :=
        mul_le_mul_of_nonneg_right (cap e he) (by positivity)
      _ = _ := by ring
  have budgets (e : ι×ι) (he : e∈J) :
      ∑ f∈(N e).filter (fun f=>f∈J),p f≤1/4 := by
    have eq : (N e).filter (fun f=>f∈J)=N e := by
      ext f
      simp [N, and_assoc, and_left_comm, and_comm]
    rw [eq]
    exact localBudget e he
  obtain ⟨w,wx,good⟩ := finite_local_lemma_sum J X bad N p xn risk budgets independence
  exact ⟨fun i=>(w i).val,fun i=>(w i).property,good⟩

end Erdos708
