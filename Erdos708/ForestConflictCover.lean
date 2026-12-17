import Erdos708.SignedWindow
import Erdos708.GroupLevelValuation
import Erdos708.FewFactorsDensity
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi

namespace Erdos708
open Finset
noncomputable section

private def increasingPairs {ι : Type*} [LinearOrder ι] (S : Finset ι) :
    Finset (ι×ι) :=
  (S ×ˢ S).filter (fun e=>e.1<e.2)

private def pairRank {ι : Type*} (h : ι→ℕ) (e : ι×ι) : ℕ :=
  ((h e.1).gcd (h e.2)).primeFactorsList.length

-- Use the pointwise minimum of prime multiplicities, as in (6.2).
private theorem gcd_lcm_pair_product {ι : Type*} (S : Finset ι) (h : ι→ℕ)
    (a : ℕ) (ap : 0<a) (hp : ∀ i∈S,0<h i) :
    a.gcd (S.lcm h) ∣ ∏ i∈S,a.gcd (h i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have pos : ∀ j∈S,0<h j := fun j hj=>hp j (mem_insert_of_mem hj)
    have nz : S.lcm h ≠ 0 := by
      intro z
      obtain ⟨j,hj,e⟩ := (Set.mem_image h (↑S : Set ι) 0).mp ((Finset.lcm_eq_zero_iff).mp z)
      exact (pos j hj).ne' e
    have ip := (hp i (mem_insert_self ..)).ne'
    have lp := Nat.lcm_ne_zero ip nz
    have g1 := (Nat.gcd_pos_of_pos_left (h i) ap).ne'
    have g2 := (Nat.gcd_pos_of_pos_left (S.lcm h) ap).ne'
    have g3 := (Nat.gcd_pos_of_pos_left (Nat.lcm (h i) (S.lcm h)) ap).ne'
    rw [lcm_insert,prod_insert hi]
    change a.gcd (Nat.lcm (h i) (S.lcm h)) ∣ _
    apply dvd_trans _ (mul_dvd_mul dvd_rfl (ih pos))
    apply (Nat.factorization_le_iff_dvd g3 (mul_ne_zero g1 g2)).mp
    intro p
    rw [Nat.factorization_gcd ap.ne' lp,Nat.factorization_lcm ip nz,
      Nat.factorization_mul g1 g2,Nat.factorization_gcd ap.ne' ip,
      Nat.factorization_gcd ap.ne' nz]
    simp only [Finsupp.inf_apply,Finsupp.sup_apply,Finsupp.add_apply,inf_eq_min,sup_eq_max]
    omega

private theorem rank_of_product {ι : Type*} (S : Finset ι) (h : ι→ℕ)
    (pos : ∀ i∈S,h i≠0) :
    (S.prod h).primeFactorsList.length=∑ i∈S,(h i).primeFactorsList.length := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have pp : ∀ j∈S,h j≠0 := fun j hj=>pos j (mem_insert_of_mem hj)
    have eq := (Nat.perm_primeFactorsList_mul (pos i (mem_insert_self ..))
      (prod_ne_zero_iff.mpr pp)).length_eq
    rw [List.length_append,ih pp] at eq
    simpa only [prod_insert hi,sum_insert hi] using eq

private theorem fibre_prime_repair {ι : Type*} [LinearOrder ι]
    (S : Finset ι) (h : ι→ℕ) (pos : ∀ i∈S,0<h i) :
    ∃ R : List ℕ, S.prod h=S.lcm h*R.prod ∧
      (∀ p∈R,p.Prime) ∧ R.length≤∑ e∈increasingPairs S,pairRank h e := by
  classical
  induction S using Finset.induction_on_max with
  | h0 => exact ⟨[],by simp,by simp,by simp [increasingPairs]⟩
  | step i S lt ih =>
    have hi : i∉S := fun x=>(lt_irrefl i) (lt i x)
    have hp : ∀ j∈S,0<h j := fun j hj=>pos j (mem_insert_of_mem hj)
    obtain ⟨R,eq,prime,len⟩ := ih hp
    let g := (h i).gcd (S.lcm h)
    have gp : 0<g := Nat.gcd_pos_of_pos_left _ (pos i (mem_insert_self ..))
    have div := gcd_lcm_pair_product S h (h i) (pos i (mem_insert_self ..)) hp
    have gn : ∀ j∈S,(h i).gcd (h j)≠0 :=
      fun j hj=>(Nat.gcd_pos_of_pos_left _ (pos i (mem_insert_self ..))).ne'
    have rl : g.primeFactorsList.length≤∑ j∈S,((h i).gcd (h j)).primeFactorsList.length := by
      rw [← rank_of_product S (fun j=>(h i).gcd (h j)) gn]
      exact (Nat.primeFactorsList_sublist_of_dvd div (prod_ne_zero_iff.mpr gn)).length_le
    refine ⟨g.primeFactorsList++R,?_,?_,?_⟩
    · rw [prod_insert hi,eq,lcm_insert,List.prod_append,Nat.prod_primeFactorsList gp.ne']
      change h i*(S.lcm h*R.prod)=Nat.lcm (h i) (S.lcm h)*(g*R.prod)
      have e : Nat.lcm (h i) (S.lcm h)*g=h i*S.lcm h := by
        rw [Nat.mul_comm _ g]
        exact Nat.gcd_mul_lcm _ _
      rw [←Nat.mul_assoc,←Nat.mul_assoc,e]
    · intro p hp
      exact (List.mem_append.mp hp).elim Nat.prime_of_mem_primeFactorsList (prime p)
    · have pairs : increasingPairs (insert i S) =
          increasingPairs S ∪ S.image (fun j=>(j,i)) := by
        ext e
        rcases e with ⟨j,k⟩
        simp only [increasingPairs,mem_filter,mem_product,mem_insert,mem_union,mem_image,Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hj,hk⟩,jk⟩
          rcases hj with rfl|hj
          · rcases hk with rfl|hk
            · exact ((lt_irrefl _) jk).elim
            · exact ((not_lt_of_ge (lt k hk).le) jk).elim
          · rcases hk with rfl|hk
            · exact Or.inr ⟨j,hj,rfl,rfl⟩
            · exact Or.inl ⟨⟨hj,hk⟩,jk⟩
        · rintro (⟨⟨hj,hk⟩,jk⟩|⟨u,hu,rfl,rfl⟩)
          · exact ⟨⟨Or.inr hj,Or.inr hk⟩,jk⟩
          · exact ⟨⟨Or.inr hu,Or.inl rfl⟩,lt u hu⟩
      have dis : Disjoint (increasingPairs S) (S.image (fun j=>(j,i))) := by
        apply disjoint_left.mpr
        intro e he he'
        obtain ⟨j,hj,rfl⟩ := mem_image.mp he'
        exact hi (mem_product.mp (mem_filter.mp he).1).2
      rw [List.length_append,pairs,sum_union dis,sum_image (fun x _ y _ e=>congrArg Prod.fst e)]
      have eqsum : (∑ j∈S,pairRank h (j,i))=
          ∑ j∈S,((h i).gcd (h j)).primeFactorsList.length := by
        apply sum_congr rfl
        intro j hj
        simp only [pairRank,Nat.gcd_comm (h j) (h i)]
      rw [eqsum]
      omega

/-- The finite edge-set definition of a forest: each nonempty induced
vertex set has at most one fewer edge than vertices. Edges are increasing
pairs, so each unordered edge is counted only once. -/
def rankConflictForest {ι : Type*} [Fintype ι] [LinearOrder ι]
    (F : Finset (ι×ι)) : Prop :=
  F⊆increasingPairs (univ : Finset ι) ∧
    ∀ S : Finset ι,S.Nonempty →
      (F.filter (fun e=>e.1∈S ∧ e.2∈S)).card≤S.card-1

/-- The deterministic bound in the proof of (6.1). The source partition
consists of a reserved full modulus, the indexed composite labels, and
the postponed simple-prime occurrences. -/
theorem tau_le_forest_conflict_outcome {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Finset ℕ) (M s b₀ a₀ : ℕ) (h point : ι→ℕ) (P : List ℕ)
    (F : Finset (ι×ι)) (forest : rankConflictForest F)
    (edges : ∀ e∈F,1<(h e.1).gcd (h e.2))
    (bounds : ∀ a∈A,0<a ∧ a≤M)
    (reserve : b₀∈window s M) (rdvd : a₀∣b₀)
    (pos : ∀ i,0<h i)
    (place : ∀ i,point i∈window s M ∧ point i≠b₀ ∧ h i∣point i)
    (source : A.prod id∣(a₀*(∏ i,h i))*P.prod)
    (budget : 1+Fintype.card ι+P.length≤2*A.card-1)
    (primeP : ∀ p∈P,p.Prime) :
    (tau A (window s M):ℝ)≤(2*A.card-1:ℕ)+
      ∑ e∈(increasingPairs (univ : Finset ι)).filter
        (fun e=>point e.1=point e.2 ∧ 1<(h e.1).gcd (h e.2)),
        ((pairRank h e:ℝ)-(if e∈F then 1 else 0)) := by
  classical
  let K := (univ : Finset ι).image point
  let S := fun b=>(univ : Finset ι).filter (fun i=>point i=b)
  let C := (increasingPairs (univ : Finset ι)).filter (fun e=>point e.1=point e.2)
  let E := F.filter (fun e=>point e.1=point e.2)
  have fresh : b₀∉K := by
    intro h'
    obtain ⟨i,_,eq⟩ := mem_image.mp h'
    exact (place i).2.1 eq
  have sub : insert b₀ K⊆window s M := by
    apply insert_subset reserve
    intro b hb
    obtain ⟨i,_,rfl⟩ := mem_image.mp hb
    exact (place i).1
  have nonempty (b : ℕ) (hb : b∈K) : (S b).Nonempty := by
    obtain ⟨i,_,eq⟩ := mem_image.mp hb
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  have repair (b : ℕ) (hb : b∈K) :
      ∃ R : List ℕ,(∏ i∈S b,h i)∣b*R.prod ∧
        (∀ p∈R,p.Prime) ∧ R.length≤∑ e∈increasingPairs (S b),pairRank h e := by
    obtain ⟨R,eq,pr,le⟩ := fibre_prime_repair (S b) h (fun i _=>pos i)
    have dv : (S b).lcm h∣b := Finset.lcm_dvd (fun i hi=>(mem_filter.mp hi).2 ▸ (place i).2.2)
    exact ⟨R,eq ▸ mul_dvd_mul dv dvd_rfl,pr,le⟩
  have assemble (T : Finset ℕ) (ts : T⊆K) :
      ∃ R : List ℕ,(∏ b∈T,∏ i∈S b,h i)∣T.prod id*R.prod ∧
        (∀ p∈R,p.Prime) ∧ R.length≤∑ b∈T,∑ e∈increasingPairs (S b),pairRank h e := by
    induction T using Finset.induction_on with
    | empty => exact ⟨[],by simp,by simp,by simp⟩
    | @insert b T hb ih =>
      obtain ⟨R,r,p,l⟩ := ih (fun u hu=>ts (mem_insert_of_mem hu))
      obtain ⟨Q,q,pr,len⟩ := repair b (ts (mem_insert_self ..))
      refine ⟨Q++R,?_,?_,?_⟩
      · rw [List.prod_append,prod_insert hb,prod_insert hb]
        convert mul_dvd_mul q r using 1 <;> ac_rfl
      · intro p hp
        exact (List.mem_append.mp hp).elim (pr p) (‹∀ p∈R,p.Prime› p)
      · rw [List.length_append,sum_insert hb]
        omega
  obtain ⟨R,rd,pr,rl⟩ := assemble K (Subset.rfl)
  have product : (∏ b∈K,∏ i∈S b,h i)=∏ i,h i :=
    prod_fiberwise_of_maps_to (fun i _=>mem_image_of_mem point (mem_univ i)) h
  rw [product] at rd
  have cov : A.prod id∣(insert b₀ K).prod id*(R++P).prod := by
    apply source.trans
    rw [prod_insert fresh,List.prod_append]
    convert mul_dvd_mul (mul_dvd_mul rdvd rd) (dvd_rfl : P.prod∣P.prod) using 1 <;> ac_rfl
  have cover := tau_le_prime_completion A (insert b₀ K) s M (R++P) bounds sub cov
    (fun p hp=>(List.mem_append.mp hp).elim (pr p) (primeP p))
  have localPairs (b : ℕ) : increasingPairs (S b) =
      C.filter (fun e=>point e.1=b) := by
    ext e
    simp only [increasingPairs,S,C,mem_filter,mem_product,mem_univ,true_and]
    constructor <;> intro h'
    · exact ⟨⟨h'.2,h'.1.1.trans h'.1.2.symm⟩,h'.1.1⟩
    · exact ⟨⟨h'.2,h'.1.2.symm.trans h'.2⟩,h'.1.1⟩
  have mapsC : ∀ e∈C,point e.1∈K := fun e _=>mem_image_of_mem point (mem_univ e.1)
  have cost : (∑ b∈K,∑ e∈increasingPairs (S b),pairRank h e)=
      ∑ e∈C,pairRank h e := by
    simp_rw [localPairs]
    exact sum_fiberwise_of_maps_to mapsC _
  rw [cost] at rl
  have localEdges (b : ℕ) : F.filter (fun e=>e.1∈S b ∧ e.2∈S b) =
      E.filter (fun e=>point e.1=b) := by
    ext e
    simp only [S,E,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨he,h1,h2⟩
      exact ⟨⟨he,h1.trans h2.symm⟩,h1⟩
    · rintro ⟨⟨he,eq⟩,h1⟩
      exact ⟨he,h1,eq.symm.trans h1⟩
  have cardS : (∑ b∈K,(S b).card)=Fintype.card ι := by
    simpa only [card_univ] using (card_eq_sum_card_image point (univ : Finset ι)).symm
  have cardE : (∑ b∈K,(E.filter (fun e=>point e.1=b)).card)=E.card :=
    (card_eq_sum_card_fiberwise (s:=E) (t:=K)
      (f:=fun e=>point e.1) (fun e _=>mem_image_of_mem point (mem_univ e.1))).symm
  have save : E.card+K.card≤Fintype.card ι := by
    have h' := sum_le_sum (s:=K) (fun b hb=>show
        (E.filter (fun e=>point e.1=b)).card+1≤(S b).card from by
      rw [←localEdges]
      have l := forest.2 (S b) (nonempty b hb)
      have p := card_pos.mpr (nonempty b hb)
      omega)
    rw [sum_add_distrib,cardE,cardS] at h'
    simpa using h'
  rw [card_insert_of_not_mem fresh,List.length_append] at cover
  have boundNat : tau A (window s M)+E.card≤
      (2*A.card-1)+(∑ e∈C,pairRank h e) := by omega
  have br : (tau A (window s M):ℝ)+E.card≤
      ((2*A.card-1:ℕ):ℝ)+(∑ e∈C,(pairRank h e:ℝ)) := by exact_mod_cast boundNat
  have eFilter : C.filter (fun e=>e∈F)=E := by
    ext e
    simp only [C,E,mem_filter]
    exact ⟨fun h'=>⟨h'.2,h'.1.2⟩,fun h'=>⟨⟨forest.1 h'.1,h'.2⟩,h'.1⟩⟩
  have eSum : (∑ e∈C,if e∈F then (1:ℝ) else 0)=E.card := by
    rw [←sum_filter,eFilter]
    simp
  have eqCost : (∑ e∈C,((pairRank h e:ℝ)-(if e∈F then 1 else 0)))=
      (∑ e∈C,(pairRank h e:ℝ))-E.card := by rw [sum_sub_distrib,eSum]
  have zero (e : ι×ι) (he : e∈C) (ng : ¬1<(h e.1).gcd (h e.2)) :
      (pairRank h e:ℝ)-(if e∈F then 1 else 0)=0 := by
    have gp := Nat.gcd_pos_of_pos_left (h e.2) (pos e.1)
    have g1 : (h e.1).gcd (h e.2)=1 := by omega
    have notF : e∉F := fun hf=>ng (edges e hf)
    simp [pairRank,g1,notF]
  have restrict : (∑ e∈C.filter (fun e=>1<(h e.1).gcd (h e.2)),
      ((pairRank h e:ℝ)-(if e∈F then 1 else 0)))=
      ∑ e∈C,((pairRank h e:ℝ)-(if e∈F then 1 else 0)) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro e he
    split
    · rfl
    · rename_i ng
      exact (zero e he ng).symm
  have filterEq : C.filter (fun e=>1<(h e.1).gcd (h e.2)) =
      (increasingPairs (univ : Finset ι)).filter
        (fun e=>point e.1=point e.2 ∧ 1<(h e.1).gcd (h e.2)) := by
    ext e
    simp [C,and_assoc]
  rw [←filterEq,restrict,eqCost]
  linarith only [br]


-- Counting the fibres of a pair of coordinates gives the exact
-- independent uniform collision probability used in (6.1).
private theorem pair_collision_probability {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : ι→Finset ℕ) (ne : ∀ i,(V i).Nonempty) (i j : ι) (ij : i≠j) :
    let Ω := Fintype.piFinset V
    (((Ω.filter (fun a=>a i=a j)).card:ℝ)/Ω.card)=
      ((V i∩V j).card:ℝ)/((V i).card*(V j).card) := by
  classical
  dsimp only
  let Ω := Fintype.piFinset V
  let C := Ω.filter (fun a=>a i=a j)
  let T := V i∩V j
  let Q := ((univ : Finset ι).erase i).erase j
  have ji : j∈(univ : Finset ι).erase i := mem_erase.mpr ⟨ij.symm,mem_univ _⟩
  have whole : Ω.card=(V i).card*(V j).card*(∏ k∈Q,(V k).card) := by
    rw [show Ω.card=∏ k,(V k).card from Fintype.card_piFinset V,
      ←mul_prod_erase univ (fun k=>(V k).card) (mem_univ i),
      ←mul_prod_erase ((univ : Finset ι).erase i) (fun k=>(V k).card) ji]
    simp only [Q]
    ring
  have cardC : C.card=∑ b∈T,(C.filter (fun a=>a i=b)).card := by
    apply card_eq_sum_card_fiberwise
    intro a ha
    have h := mem_filter.mp ha
    have hm := Fintype.mem_piFinset.mp h.1
    apply mem_inter.mpr
    change a i∈V i ∧ a i∈V j
    exact ⟨hm i,by rw [h.2]; exact hm j⟩
  have fibre (b : ℕ) (hb : b∈T) :
      (C.filter (fun a=>a i=b)).card=∏ k∈Q,(V k).card := by
    let W : ι→Finset ℕ := fun k=>if k=i∨k=j then {b} else V k
    have eq : C.filter (fun a=>a i=b)=Fintype.piFinset W := by
      ext a
      simp only [C,Ω,mem_filter,Fintype.mem_piFinset]
      constructor
      · rintro ⟨⟨h,e⟩,ab⟩ k
        by_cases hk : k=i∨k=j
        · rcases hk with rfl|rfl
          · simp [W,ab]
          · simp [W,e.symm.trans ab]
        · simpa [W,hk] using h k
      · intro h
        have hi : a i=b := by simpa [W] using h i
        have hj : a j=b := by simpa [W] using h j
        refine ⟨⟨?_,hi.trans hj.symm⟩,hi⟩
        intro k
        by_cases hk : k=i∨k=j
        · rcases hk with rfl|rfl
          · rw [hi]; exact (mem_inter.mp hb).1
          · rw [hj]; exact (mem_inter.mp hb).2
        · simpa [W,hk] using h k
    rw [eq,Fintype.card_piFinset,
      ←mul_prod_erase univ (fun k=>(W k).card) (mem_univ i),
      ←mul_prod_erase ((univ : Finset ι).erase i) (fun k=>(W k).card) ji]
    have wi : (W i).card=1 := by simp [W]
    have wj : (W j).card=1 := by simp [W]
    rw [wi,wj,one_mul,one_mul]
    apply prod_congr rfl
    intro k hk
    have hk' := mem_erase.mp hk
    have k' := mem_erase.mp hk'.2
    simp [W,hk'.1,k'.1]
  rw [sum_congr rfl fibre] at cardC
  have cardC' : C.card=T.card*(∏ k∈Q,(V k).card) := by
    simpa [sum_const,nsmul_eq_mul] using cardC
  have eq : C.card*((V i).card*(V j).card)=T.card*Ω.card := by
    rw [cardC',whole]
    ring
  have op : (0:ℝ)<Ω.card := by
    exact_mod_cast card_pos.mpr (Fintype.piFinset_nonempty.mpr ne)
  have ip : (0:ℝ)<(V i).card := by exact_mod_cast card_pos.mpr (ne i)
  have jp : (0:ℝ)<(V j).card := by exact_mod_cast card_pos.mpr (ne j)
  change (C.card:ℝ)/Ω.card=(T.card:ℝ)/((V i).card*(V j).card)
  apply (div_eq_div_iff op.ne' (mul_pos ip jp).ne').mpr
  exact_mod_cast eq

/-- Lemma 5, equation (6.1): average the original deterministic
forest correction over independent uniform representatives. -/
theorem tau_le_forest_conflict {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Finset ℕ) (M s b₀ a₀ : ℕ) (h : ι→ℕ) (V : ι→Finset ℕ) (P : List ℕ)
    (F : Finset (ι×ι)) (forest : rankConflictForest F)
    (edges : ∀ e∈F,1<(h e.1).gcd (h e.2))
    (bounds : ∀ a∈A,0<a ∧ a≤M)
    (reserve : b₀∈window s M) (rdvd : a₀∣b₀)
    (pos : ∀ i,0<h i) (ne : ∀ i,(V i).Nonempty)
    (place : ∀ i b,b∈V i→b∈window s M ∧ b≠b₀ ∧ h i∣b)
    (source : A.prod id∣(a₀*(∏ i,h i))*P.prod)
    (budget : 1+Fintype.card ι+P.length≤2*A.card-1)
    (primeP : ∀ p∈P,p.Prime) :
    (tau A (window s M):ℝ)≤(2*A.card-1:ℕ)+
      ∑ e∈(increasingPairs (univ : Finset ι)).filter (fun e=>1<(h e.1).gcd (h e.2)),
        ((pairRank h e:ℝ)-(if e∈F then 1 else 0))*
        (((V e.1∩V e.2).card:ℝ)/((V e.1).card*(V e.2).card)) := by
  classical
  let Ω := Fintype.piFinset V
  let J := (increasingPairs (univ : Finset ι)).filter (fun e=>1<(h e.1).gcd (h e.2))
  let c := fun e : ι×ι=>(pairRank h e:ℝ)-(if e∈F then 1 else 0)
  let B : ℝ := (2*A.card-1:ℕ)
  let t : ℝ := tau A (window s M)
  have op : (0:ℝ)<Ω.card := by
    exact_mod_cast card_pos.mpr (Fintype.piFinset_nonempty.mpr ne)
  have each (a : ι→ℕ) (ha : a∈Ω) :
      t≤B+∑ e∈J,if a e.1=a e.2 then c e else 0 := by
    have b := tau_le_forest_conflict_outcome A M s b₀ a₀ h a P F forest edges
      bounds reserve rdvd pos (fun i=>place i (a i) (Fintype.mem_piFinset.mp ha i))
      source budget primeP
    have eq : J.filter (fun e=>a e.1=a e.2)=
        (increasingPairs (univ : Finset ι)).filter
          (fun e=>a e.1=a e.2 ∧ 1<(h e.1).gcd (h e.2)) := by
      ext e
      simp [J,and_assoc,and_comm,and_left_comm]
    rw [←sum_filter,eq]
    exact b
  have total := sum_le_sum (s:=Ω) each
  have term (e : ι×ι) (he : e∈J) :
      (∑ a∈Ω,if a e.1=a e.2 then c e else 0)/Ω.card=
        c e*(((V e.1∩V e.2).card:ℝ)/((V e.1).card*(V e.2).card)) := by
    have lt : e.1<e.2 := (mem_filter.mp (mem_filter.mp he).1).2
    have eq := pair_collision_probability V ne e.1 e.2 lt.ne
    rw [←sum_filter]
    simp only [sum_const,nsmul_eq_mul]
    rw [mul_comm, mul_div_assoc]
    exact congrArg (fun x : ℝ=>c e*x) eq
  have av := div_le_div_of_nonneg_right total op.le
  rw [sum_add_distrib,sum_comm (s:=Ω) (t:=J)] at av
  simp only [sum_const,nsmul_eq_mul] at av
  have cancel (q : ℝ) : (Ω.card:ℝ)*q/Ω.card=q := by
    field_simp [op.ne']
  rw [add_div,cancel,cancel] at av
  rw [show (∑ e∈J,∑ a∈Ω,if a e.1=a e.2 then c e else 0)/Ω.card =
        ∑ e∈J,(∑ a∈Ω,if a e.1=a e.2 then c e else 0)/Ω.card by
          simp only [div_eq_mul_inv,sum_mul]] at av
  rw [sum_congr rfl term] at av
  exact av


/-- Lemma 5 for the original signed intervals, including those
containing zero. Reflection preserves the lists and their intersections. -/
theorem signedTau_le_forest_conflict {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Finset ℕ) (M : ℕ) (x b₀ : ℤ) (a₀ : ℕ) (h : ι→ℕ)
    (V : ι→Finset ℤ) (P : List ℕ)
    (F : Finset (ι×ι)) (forest : rankConflictForest F)
    (edges : ∀ e∈F,1<(h e.1).gcd (h e.2))
    (bounds : ∀ a∈A,0<a ∧ a≤M)
    (reserve : b₀∈signedWindow x M) (rdvd : (a₀:ℤ)∣b₀)
    (pos : ∀ i,0<h i) (ne : ∀ i,(V i).Nonempty)
    (place : ∀ i b,b∈V i→b∈signedWindow x M ∧ b≠b₀ ∧ (h i:ℤ)∣b)
    (source : A.prod id∣(a₀*(∏ i,h i))*P.prod)
    (budget : 1+Fintype.card ι+P.length≤2*A.card-1)
    (primeP : ∀ p∈P,p.Prime) :
    (signedTau A (signedWindow x M):ℝ)≤(2*A.card-1:ℕ)+
      ∑ e∈(increasingPairs (univ : Finset ι)).filter (fun e=>1<(h e.1).gcd (h e.2)),
        ((pairRank h e:ℝ)-(if e∈F then 1 else 0))*
        (((V e.1∩V e.2).card:ℝ)/((V e.1).card*(V e.2).card)) := by
  classical
  let I := signedWindow x M
  let J := (increasingPairs (univ : Finset ι)).filter (fun e=>1<(h e.1).gcd (h e.2))
  have lift (s : ℕ) (f : ℕ→ℤ) (inj : Function.Injective f)
      (abs : ∀ b,(f b).natAbs=b)
      (inv : ∀ b∈I,f b.natAbs=b)
      (pre : ∀ b∈I,b.natAbs∈window s M)
      (inside : ∀ b∈window s M,f b∈I) :
      (signedTau A I:ℝ)≤(2*A.card-1:ℕ)+
        ∑ e∈J,((pairRank h e:ℝ)-(if e∈F then 1 else 0))*
          (((V e.1∩V e.2).card:ℝ)/((V e.1).card*(V e.2).card)) := by
    let W := fun i=>(V i).image Int.natAbs
    have ai : Set.InjOn Int.natAbs (↑I : Set ℤ) := by
      intro b hb c hc eq
      rw [←inv b hb,←inv c hc,eq]
    have vs (i : ι) : V i⊆I := fun b hb=>(place i b hb).1
    have wc (i : ι) : (W i).card=(V i).card :=
      card_image_of_injOn (fun a ha b hb eq=>ai (vs i ha) (vs i hb) eq)
    have wi (i j : ι) : (W i∩W j).card=(V i∩V j).card := by
      have u : Set.InjOn Int.natAbs ((↑(V i) : Set ℤ)∪↑(V j)) := by
        intro a ha b hb eq
        exact ai (ha.elim (fun h=>vs i h) (fun h=>vs j h))
          (hb.elim (fun h=>vs i h) (fun h=>vs j h)) eq
      change ((V i).image Int.natAbs∩(V j).image Int.natAbs).card=_
      rw [←image_inter_of_injOn _ _ u]
      exact card_image_of_injOn (fun a ha b hb eq=>ai (vs i (mem_inter.mp ha).1)
        (vs i (mem_inter.mp hb).1) eq)
    have divabs {a : ℕ} {b : ℤ} (d : (a:ℤ)∣b) : a∣b.natAbs := by
      rwa [←Int.natCast_dvd_natCast,Int.dvd_natAbs]
    have wplace (i : ι) (b : ℕ) (hb : b∈W i) :
        b∈window s M ∧ b≠b₀.natAbs ∧ h i∣b := by
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
      have p := place i c hc
      exact ⟨pre c p.1,fun e=>p.2.1 (ai p.1 reserve e),divabs p.2.2⟩
    have hpos := tau_le_forest_conflict A M s b₀.natAbs a₀ h W P F forest edges
      bounds (pre b₀ reserve) (divabs rdvd) pos
      (fun i=>(ne i).image _) wplace source budget primeP
    change (tau A (window s M):ℝ)≤(2*A.card-1:ℕ)+
      ∑ e∈J,((pairRank h e:ℝ)-(if e∈F then 1 else 0))*
        (((W e.1∩W e.2).card:ℝ)/((W e.1).card*(W e.2).card)) at hpos
    simp_rw [wi,wc] at hpos
    have adm : Admissible A (window s M) :=
      admissible_of_covers (fun a ha=>(bounds a ha).1.ne')
        (fun b hb=>by have hh := (mem_Ioc.mp hb).1; omega)
        (fun a ha=>(bounds a ha).2) (whole_window_covers s bounds)
    have ex : (sizes (window s M) (Admissible A)).Nonempty :=
      ⟨(window s M).card,window s M,Finset.Subset.rfl,adm,rfl⟩
    obtain ⟨B,sub,ba,card⟩ := Nat.sInf_mem ex
    have subset : B.image f⊆I := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact inside a (sub ha)
    have sa : signedAdmissible A (B.image f) := by
      let absHom : ℤ→*ℕ :=
        {toFun:=Int.natAbs,map_one':=rfl,map_mul':=Int.natAbs_mul}
      have target : (∏ b∈B.image f,b).natAbs=∏ b∈B.image f,b.natAbs :=
        map_prod absHom id (B.image f)
      have src : (∏ a∈A,(a:ℤ)).natAbs=∏ a∈A,a := by
        rw [show (∏ a∈A,(a:ℤ))=((∏ a∈A,a : ℕ):ℤ) by push_cast; rfl,
          Int.natAbs_natCast]
      unfold signedAdmissible
      rw [←Int.natAbs_dvd_natAbs,src,target,Finset.prod_image (fun a _ b _ e=>inj e)]
      simpa only [abs] using ba
    have le : signedTau A I≤tau A (window s M) :=
      Nat.sInf_le (s:={k : ℕ | ∃ B⊆I,signedAdmissible A B ∧ B.card=k})
        ⟨B.image f,subset,sa,(card_image_of_injective B inj).trans card⟩
    exact (by exact_mod_cast le : (signedTau A I:ℝ)≤tau A (window s M)).trans hpos
  change (signedTau A I:ℝ)≤(2*A.card-1:ℕ)+
    ∑ e∈J,((pairRank h e:ℝ)-(if e∈F then 1 else 0))*
      (((V e.1∩V e.2).card:ℝ)/((V e.1).card*(V e.2).card))
  by_cases hz : (0:ℤ)∈I
  · have one : signedTau A I≤1 :=
      Nat.sInf_le ⟨{0},singleton_subset_iff.mpr hz,by simp [signedAdmissible],by simp⟩
    have nn : 0≤∑ e∈J,((pairRank h e:ℝ)-(if e∈F then 1 else 0))*
        (((V e.1∩V e.2).card:ℝ)/((V e.1).card*(V e.2).card)) := by
      apply sum_nonneg
      intro e he
      apply mul_nonneg _ (by positivity)
      have gt := (mem_filter.mp he).2
      have rank : 1≤pairRank h e := by
        unfold pairRank
        by_contra bad
        have zero : ((h e.1).gcd (h e.2)).primeFactorsList.length=0 := by omega
        have prod := Nat.prod_primeFactorsList (show (h e.1).gcd (h e.2)≠0 by omega)
        rw [List.length_eq_zero_iff.mp zero,List.prod_nil] at prod
        omega
      have rr : (1:ℝ)≤pairRank h e := by exact_mod_cast rank
      split <;> linarith
    have base : (1:ℝ)≤(2*A.card-1:ℕ) := by exact_mod_cast (show 1≤2*A.card-1 by omega)
    have o : (signedTau A I:ℝ)≤1 := by exact_mod_cast one
    linarith
  by_cases hx : 0≤x
  · let s := x.toNat
    have sx : (s:ℤ)=x := Int.toNat_of_nonneg hx
    apply lift s (fun b=>(b:ℤ)) (fun a b e=>by change (a:ℤ)=(b:ℤ) at e; omega) Int.natAbs_natCast
    · intro b hb
      have hh := mem_Ioc.mp hb
      exact Int.natAbs_of_nonneg (by omega)
    · intro b hb
      have hh := mem_Ioc.mp hb
      have eq := Int.natAbs_of_nonneg (show 0≤b by omega)
      apply mem_Ioc.mpr
      omega
    · intro b hb
      have hh := mem_Ioc.mp hb
      apply mem_Ioc.mpr
      omega
  · have he : x+(M:ℤ)<0 :=
      lt_of_not_ge (fun h=>hz (mem_Ioc.mpr ⟨lt_of_not_ge hx,h⟩))
    let s := (-x-(M:ℤ)-1).toNat
    have sx : (s:ℤ)=-x-(M:ℤ)-1 := Int.toNat_of_nonneg (by omega)
    apply lift s (fun b=>-(b:ℤ)) (fun a b e=>by change -(a:ℤ)=-(b:ℤ) at e; omega) (fun b=>by simp)
    · intro b hb
      have hh := mem_Ioc.mp hb
      have eq := Int.natAbs_of_nonneg (show 0≤-b by omega)
      rw [Int.natAbs_neg] at eq
      omega
    · intro b hb
      have hh := mem_Ioc.mp hb
      have eq := Int.natAbs_of_nonneg (show 0≤-b by omega)
      rw [Int.natAbs_neg] at eq
      apply mem_Ioc.mpr
      omega
    · intro b hb
      have hh := mem_Ioc.mp hb
      apply mem_Ioc.mpr
      omega

end
end Erdos708
