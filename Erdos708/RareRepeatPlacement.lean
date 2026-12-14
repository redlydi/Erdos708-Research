import Erdos708.RareRepeatBudget
import Erdos708.IndependentListLLL
import Erdos708.Factors
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Erdos708
open Finset

def reservedMultipleList (s M h b : ℕ) : Finset ℕ :=
  ((window s M).filter (h∣·)).erase b

/-- The full list, after reserving one point, retains the lower bound
M/(2h) whenever h is at most M/4. -/
theorem reserved_multiple_list_lower (s M h b : ℕ) (hp : 0<h)
    (space : 4*h≤M) :
    (M:ℝ)/(2*h)≤(reservedMultipleList s M h b).card := by
  have lo := (countLevel_window_error s M h hp).1
  have er : countLevel (window s M) h ≤ (reservedMultipleList s M h b).card+1 := by
    unfold reservedMultipleList countLevel
    by_cases hb : b∈(window s M).filter (h∣·)
    · rw [card_erase_of_mem hb]
      have hp := card_pos.mpr ⟨b,hb⟩
      omega
    · rw [erase_eq_of_not_mem hb]
      omega
  have hr : (0:ℝ)<h := by exact_mod_cast hp
  have f : (M:ℝ)/h < ((M/h:ℕ):ℝ)+1 := by
    apply (div_lt_iff₀ hr).mpr
    exact_mod_cast (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self (M/h))
  have l : ((M/h:ℕ):ℝ)≤(reservedMultipleList s M h b).card+1 := by exact_mod_cast lo.trans er
  have sp : 4≤(M:ℝ)/h := (le_div_iff₀ hr).mpr (by exact_mod_cast space)
  rw [show (M:ℝ)/(2*h)=((M:ℝ)/h)/2 by ring]
  linarith

/-- Arithmetic pair collision inequality (1.5) for the actual lists,
including repeated numerical labels. -/
theorem reserved_multiple_collision (s M h k b : ℕ)
    (mp : 0<M) (hp : 0<h) (kp : 0<k)
    (hs : 4*h≤M) (ks : 4*k≤M) (short : h.lcm k≤M) :
    ((reservedMultipleList s M h b ∩ reservedMultipleList s M k b).card:ℝ) ≤
      (8*(h.gcd k:ℝ)/M)*(reservedMultipleList s M h b).card*
        (reservedMultipleList s M k b).card := by
  let X := reservedMultipleList s M h b
  let Y := reservedMultipleList s M k b
  have inc : X∩Y⊆(window s M).filter (fun a=>h∣a ∧ k∣a) := by
    intro a ha
    obtain ⟨hx,hy⟩ := mem_inter.mp ha
    have h := mem_filter.mp (mem_of_mem_erase hx)
    have k := mem_filter.mp (mem_of_mem_erase hy)
    exact mem_filter.mpr ⟨h.1,h.2,k.2⟩
  have c := (card_le_card inc).trans (count_common_multiples s M h k hp kp)
  have cr : ((X∩Y).card:ℝ)≤((M/(h.lcm k):ℕ):ℝ)+1 := by exact_mod_cast c
  have lp : 0<h.lcm k := Nat.lcm_pos hp kp
  have lr : (0:ℝ)<h.lcm k := by exact_mod_cast lp
  have mr : (0:ℝ)<M := by exact_mod_cast mp
  have hr : (0:ℝ)<h := by exact_mod_cast hp
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have div : ((M/(h.lcm k):ℕ):ℝ)≤(M:ℝ)/(h.lcm k) :=
    (le_div_iff₀ lr).mpr (by exact_mod_cast Nat.div_mul_le_self M (h.lcm k))
  have one : 1≤(M:ℝ)/(h.lcm k) :=
    (le_div_iff₀ lr).mpr (by simpa using (show ((h.lcm k):ℝ)≤M by exact_mod_cast short))
  have hx := reserved_multiple_list_lower s M h b hp hs
  have hy := reserved_multiple_list_lower s M k b kp ks
  have prod := mul_le_mul hx hy (by positivity) (Nat.cast_nonneg _)
  have gcd : (h.gcd k:ℝ)*(h.lcm k:ℝ)=(h:ℝ)*k := by exact_mod_cast Nat.gcd_mul_lcm h k
  have e : (2*(M:ℝ))/(h.lcm k)=
      (8*(h.gcd k:ℝ)/M)*((M:ℝ)/(2*h)*((M:ℝ)/(2*k))) := by
    field_simp [lr.ne',mr.ne',hr.ne',kr.ne']
    nlinarith only [gcd]
  change ((X∩Y).card:ℝ)≤_
  calc
    _ ≤ 2*(M:ℝ)/(h.lcm k) := by
      rw [mul_div_assoc]
      linarith only [cr,div,one]
    _ = _ := e
    _ ≤ (8*(h.gcd k:ℝ)/M)*X.card*Y.card := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left prod (by positivity)

set_option maxHeartbeats 900000 in
/-- The shared direct row criterion for bounded and growing factor rank.
The same local lemma handles repeated numerical labels. -/
theorem gcd_budget_placement {ι : Type*} [Fintype ι] [LinearOrder ι]
    (label : ι→ℕ) (s M b : ℕ) (mp : 0<M)
    (bounds : ∀ i,0<label i ∧ 4*label i≤M)
    (greedy : ∀ i p,p.Prime→p∣label i→(label i)^2≤M*p)
    (rowBudget : ∀ i,
      (∑ j∈(univ : Finset ι).filter (fun j=>1<(label i).gcd (label j)),
        ((label i).gcd (label j):ℝ))≤(M:ℝ)/64) :
    ∃ a : ι→ℕ,(∀ i,a i∈reservedMultipleList s M (label i) b) ∧
      ∀ i j,i≠j→a i=a j→(label i).Coprime (label j) := by
  classical
  let V := fun i=>reservedMultipleList s M (label i) b
  let J := ((univ : Finset ι)×ˢ(univ : Finset ι)).filter
    (fun e=>e.1<e.2 ∧ 1<(label e.1).gcd (label e.2))
  let p := fun e : ι×ι=>8*((label e.1).gcd (label e.2):ℝ)/M
  have mr : (0:ℝ)<M := by exact_mod_cast mp
  have nn (e : ι×ι) : 0≤p e := by dsimp [p]; positivity
  have budget (i : ι) :
      (∑ j∈(univ : Finset ι).filter (fun j=>1<(label i).gcd (label j)),p (i,j))≤1/8 := by
    calc
      _ = 8*(∑ j∈(univ : Finset ι).filter (fun j=>1<(label i).gcd (label j)),
          ((label i).gcd (label j):ℝ))/M := by simp [p,div_eq_mul_inv,← sum_mul,← mul_sum]
      _ ≤ 8*((M:ℝ)/64)/M :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (rowBudget i) (by norm_num)) mr.le
      _ ≤ _ := (div_le_iff₀ mr).mpr (by linarith)
  have incident (i : ι) :
      (∑ e∈J.filter (fun e=>e.1=i∨e.2=i),p e)≤1/8 := by
    let E := J.filter (fun e=>e.1=i∨e.2=i)
    let other := fun e : ι×ι=>if e.1=i then e.2 else e.1
    let R := (univ : Finset ι).filter (fun j=>1<(label i).gcd (label j))
    have maps : E.image other⊆R := by
      intro j hj
      obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      have data := (mem_filter.mp (mem_filter.mp he).1).2
      rcases (mem_filter.mp he).2 with h|h
      · simpa [R,other,h] using data.2
      · have ne : e.1≠i := fun eq=>data.1.ne (eq.trans h.symm)
        simpa [R,other,ne,h,Nat.gcd_comm] using data.2
    have eqRisk (e : ι×ι) (he : e∈E) : p e=p (i,other e) := by
      rcases (mem_filter.mp he).2 with h|h
      · simp [p,other,h]
      · have ne : e.1≠i := fun eq=>(mem_filter.mp (mem_filter.mp he).1).2.1.ne (eq.trans h.symm)
        simp [p,other,ne,h,Nat.gcd_comm]
    have inj : Set.InjOn other (↑E : Set _) := by
      intro e he f hf same
      have el := (mem_filter.mp (mem_filter.mp he).1).2.1
      have fl := (mem_filter.mp (mem_filter.mp hf).1).2.1
      rcases (mem_filter.mp he).2 with e1|e2 <;>
        rcases (mem_filter.mp hf).2 with f1|f2
      · exact Prod.ext (e1.trans f1.symm) (by simpa [other,e1,f1] using same)
      · have fn : f.1≠i := fun eq=>fl.ne (eq.trans f2.symm)
        have eq : e.2=f.1 := by simpa [other,e1,fn] using same
        have h₁ : i < e.2 := by simpa only [e1] using el
        have h₂ : f.1 < i := by simpa only [f2] using fl
        rw [eq] at h₁
        exact False.elim (not_lt_of_ge h₁.le h₂)
      · have en : e.1≠i := fun eq=>el.ne (eq.trans e2.symm)
        have eq : e.1=f.2 := by simpa [other,en,f1] using same
        have h₁ : i < f.2 := by simpa only [f1] using fl
        have h₂ : e.1 < i := by simpa only [e2] using el
        rw [← eq] at h₁
        exact False.elim (not_lt_of_ge h₁.le h₂)
      · have en : e.1≠i := fun eq=>el.ne (eq.trans e2.symm)
        have fn : f.1≠i := fun eq=>fl.ne (eq.trans f2.symm)
        exact Prod.ext (by simpa [other,en,fn] using same) (e2.trans f2.symm)
    change ∑ e∈E,p e≤_
    calc
      _ = ∑ e∈E,p (i,other e) := sum_congr rfl eqRisk
      _ = ∑ j∈E.image other,p (i,j) := (sum_image (f:=fun j=>p (i,j)) inj).symm
      _ ≤ ∑ j∈R,p (i,j) := sum_le_sum_of_subset_of_nonneg maps (fun j _ _=>nn _)
      _ ≤ _ := budget i
  have risk (e : ι×ι) (he : e∈J) : 0≤p e ∧ p e≤1/4 := by
    have one := single_le_sum (f:=p) (fun f _=>nn f)
      (mem_filter.mpr ⟨he,Or.inl rfl⟩ : e∈J.filter (fun f=>f.1=e.1∨f.2=e.1))
    exact ⟨nn e,one.trans ((incident e.1).trans (by norm_num))⟩
  have localBudget (e : ι×ι) (he : e∈J) :
      ∑ f∈J.filter (edgeMeets e),p f≤1/4 := by
    let L := J.filter (fun f=>f.1=e.1∨f.2=e.1)
    let R := J.filter (fun f=>f.1=e.2∨f.2=e.2)
    have inc : J.filter (edgeMeets e)⊆L∪R := by
      intro f hf
      obtain ⟨fj,meet⟩ := mem_filter.mp hf
      rcases meet with h|h|h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨fj,Or.inl h.symm⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨fj,Or.inr h.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨fj,Or.inl h.symm⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨fj,Or.inr h.symm⟩)
    have sub := sum_le_sum_of_subset_of_nonneg inc (fun f _ _=>nn f)
    have un := sum_union_inter (s₁:=L) (s₂:=R) (f:=p)
    have nonneg : 0≤∑ f∈L∩R,p f := sum_nonneg (fun f _=>nn f)
    linarith only [sub,un,nonneg,incident e.1,incident e.2]
  have ratio (e : ι×ι) (he : e∈J) :
      ((V e.1∩V e.2).card:ℝ)≤p e*((V e.1).card:ℝ)*(V e.2).card := by
    let g := (label e.1).gcd (label e.2)
    have gt : 1<g := (mem_filter.mp he).2.2
    have prime : g.minFac.Prime := Nat.minFac_prime (by omega)
    have hd := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
    have kd := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
    have short := conflicting_lcm_le prime hd kd (greedy _ _ prime hd) (greedy _ _ prime kd)
    exact reserved_multiple_collision s M _ _ b mp (bounds e.1).1 (bounds e.2).1
      (bounds e.1).2 (bounds e.2).2 short
  have ne (i : ι) : (V i).Nonempty := by
    have h := reserved_multiple_list_lower s M (label i) b (bounds i).1 (bounds i).2
    have li : (0:ℝ)<label i := by exact_mod_cast (bounds i).1
    have pos : (0:ℝ)<(V i).card := (div_pos mr (mul_pos (by norm_num) li)).trans_le h
    exact card_pos.mp (by exact_mod_cast pos)
  obtain ⟨a,place,free⟩ := independent_list_local_lemma V J ne
    (fun e he=>(mem_filter.mp he).2.1.ne) p risk ratio localBudget
  refine ⟨a,place,?_⟩
  intro i j ij eq
  change (label i).gcd (label j)=1
  apply Classical.byContradiction
  intro no
  have gt : 1<(label i).gcd (label j) := by
    have gp := Nat.gcd_pos_of_pos_left (label j) (bounds i).1
    omega
  rcases lt_or_gt_of_ne ij with h|h
  · exact free (i,j) (mem_filter.mpr ⟨by simp,h,gt⟩) eq
  · exact free (j,i) (mem_filter.mpr ⟨by simp,h,by rwa [Nat.gcd_comm]⟩) eq.symm

/-- The original rare-repeat sufficient condition implies the direct gcd budget. -/
theorem rare_repeat_placement {ι : Type*} [Fintype ι] [LinearOrder ι]
    (label : ι→ℕ) (s M b : ℕ) (K : ℝ) (mp : 0<M) (kn : 0≤K)
    (bounds : ∀ i,0<label i ∧ 4*label i≤M)
    (greedy : ∀ i p,p.Prime→p∣label i→(label i)^2≤M*p)
    (mult : ∀ h : ℕ,(h:ℝ)*((univ : Finset ι).filter (fun i=>label i=h)).card≤K)
    (small : ∀ i,K*((label i).divisors.card:ℝ)*(1+Real.log M)≤(M:ℝ)/64) :
    ∃ a : ι→ℕ,(∀ i,a i∈reservedMultipleList s M (label i) b) ∧
      ∀ i j,i≠j→a i=a j→(label i).Coprime (label j) := by
  apply gcd_budget_placement label s M b mp bounds greedy
  intro i
  exact (rare_repeat_gcd_budget (univ : Finset ι) label M (label i) K mp
    (bounds i).1 kn (fun j _=>⟨(bounds j).1,by have := (bounds j).2; omega⟩) mult).trans (small i)

/-- The finite form of Theorem 4.1 for the actual composite occurrences
and postponed primes of a two-block split. The reserved full modulus is
paid first; no conflict is charged twice and no new arithmetic hypothesis
is imposed on the postponed primes. -/
theorem tau_le_rare_repeat_cover {ι : Type*} [Fintype ι] [LinearOrder ι]
    (A : Finset ℕ) (label : ι→ℕ) (s M b a₀ : ℕ) (K : ℝ) (P : List ℕ)
    (mp : 0<M) (kn : 0≤K)
    (sourceBounds : ∀ a∈A,0<a ∧ a≤M)
    (reserve : b∈window s M) (rdvd : a₀∣b)
    (source : A.prod id ∣ (a₀ * (∏ i, label i)) * P.prod)
    (budget : 1 + Fintype.card ι + P.length ≤ 2*A.card-1)
    (primeP : ∀ p∈P,p.Prime)
    (bounds : ∀ i,0<label i ∧ 4*label i≤M)
    (greedy : ∀ i p,p.Prime→p∣label i→(label i)^2≤M*p)
    (mult : ∀ h : ℕ,(h:ℝ)*((univ : Finset ι).filter (fun i=>label i=h)).card≤K)
    (small : ∀ i,K*((label i).divisors.card:ℝ)*(1+Real.log M)≤(M:ℝ)/64) :
    tau A (window s M) ≤ 2*A.card-1 := by
  obtain ⟨a,place,cp⟩ := rare_repeat_placement label s M b K mp kn bounds greedy mult small
  apply tau_le_coprime_assignment A s M b a₀ univ label a P sourceBounds reserve rdvd
  · intro i hi
    have h := place i
    unfold reservedMultipleList at h
    obtain ⟨nw,hm⟩ := mem_erase.mp h
    obtain ⟨w,d⟩ := mem_filter.mp hm
    exact ⟨w,nw,d⟩
  · intro i hi j hj ne eq
    exact cp i j ne eq
  · exact source
  · simpa using budget
  · exact primeP

/-- The indexed blocks retain both occurrences even when their values
coincide, and exclude the reserved source modulus. -/
def splitLabel (u v : ℕ → ℕ) (i : ℕ × Bool) : ℕ :=
  if i.2 then u i.1 else v i.1

def compositeOccurrences (A : Finset ℕ) (a₀ : ℕ) (u v : ℕ → ℕ) :
    Finset (ℕ × Bool) :=
  ((A.erase a₀) ×ˢ (univ : Finset Bool)).filter
    (fun i => 1 < splitLabel u v i ∧ ¬ (splitLabel u v i).Prime)

/-- Theorem 4.1 on the actual indexed two-block split of the source.
The two-block property is precisely Lemma 1.1; unit and prime blocks
are handled separately. M ≥ 64 is an explicit sufficient size threshold. -/
theorem tau_le_rare_repeat_split (A : Finset ℕ) (s M a₀ : ℕ) (u v : ℕ→ℕ) (K : ℝ)
    (ha₀ : a₀∈A) (large : 64≤M) (kn : 0≤K)
    (bounds : ∀ a∈A,2≤a ∧ a≤M)
    (split : ∀ a∈A,a=u a*v a)
    (greedy : ∀ a∈A,∀ h∈[u a,v a],∀ p,p.Prime→p∣h→h^2≤a*p)
    (mult : ∀ h : ℕ,(h:ℝ)*((compositeOccurrences A a₀ u v).filter
      (fun i=>splitLabel u v i=h)).card≤K)
    (small : ∀ i∈compositeOccurrences A a₀ u v,
      K*((splitLabel u v i).divisors.card:ℝ)*(1+Real.log M)≤(M:ℝ)/64) :
    tau A (window s M) ≤ 2*A.card-1 := by
  classical
  let S := (A.erase a₀) ×ˢ (univ : Finset Bool)
  let h := splitLabel u v
  let C := compositeOccurrences A a₀ u v
  let R := S.filter (fun i=>(h i).Prime)
  let P := R.toList.map h
  have ac (i : ℕ×Bool) (hi : i∈S) : i.1∈A :=
    mem_of_mem_erase (mem_product.mp hi).1
  have hb (i : ℕ×Bool) (hi : i∈S) : h i∈[u i.1,v i.1] := by
    cases e : i.2 <;> simp [h,splitLabel,e]
  have hpos (i : ℕ×Bool) (hi : i∈S) : 0<h i := by
    have hp : 0<u i.1*v i.1 := by
      rw [← split i.1 (ac i hi)]
      exact lt_of_lt_of_le (by decide : 0<2) (bounds i.1 (ac i hi)).1
    cases e : i.2
    · simpa [h,splitLabel,e] using Nat.pos_of_mul_pos_left hp
    · simpa [h,splitLabel,e] using Nat.pos_of_mul_pos_right hp
  have cg (i : ℕ×Bool) (hi : i∈C) (p : ℕ) (hp : p.Prime) (hd : p∣h i) :
      (h i)^2≤M*p := by
    have hs : i∈S := (mem_filter.mp hi).1
    exact (greedy i.1 (ac i hs) (h i) (hb i hs) p hp hd).trans
      (Nat.mul_le_mul_right p (bounds i.1 (ac i hs)).2)
  have space (i : ℕ×Bool) (hi : i∈C) : 4*h i≤M := by
    have data := (mem_filter.mp hi).2
    have cube := composite_label_cube data.1 data.2 (cg i hi)
    by_contra! bad
    have strict : M^3 < (4*h i)^3 := Nat.pow_lt_pow_left bad (by decide)
    have le : 64*M^2≤M^3 := by
      calc
        _ ≤ M*M^2 := Nat.mul_le_mul_right _ large
        _ = _ := by ring
    nlinarith only [cube,strict,le]
  have dis : Disjoint C R := disjoint_left.mpr (fun i hi hr=>
    (mem_filter.mp hi).2.2 (mem_filter.mp hr).2)
  have cs : C⊆S := filter_subset _ _
  have rs : R⊆S := filter_subset _ _
  have count : C.card+R.card≤S.card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset cs rs)
  have total : S.card+1=2*A.card-1 := by
    have ap := card_pos.mpr (show A.Nonempty from ⟨a₀,ha₀⟩)
    simp [S,card_erase_of_mem ha₀]
    omega
  have prodCR : C.prod h * R.prod h = S.prod h := by
    rw [← prod_union dis]
    apply prod_subset (union_subset cs rs)
    intro i hi hn
    change h i = 1
    by_cases le : h i ≤ 1
    · exact Nat.le_antisymm le (Nat.succ_le_of_lt (hpos i hi))
    · have gt : 1 < h i := lt_of_not_ge le
      exfalso
      by_cases prime : (h i).Prime
      · exact hn (mem_union_right _ (mem_filter.mpr ⟨hi,prime⟩))
      · exact hn (mem_union_left _ (mem_filter.mpr ⟨hi,gt,prime⟩))
  have prodS : S.prod h = (A.erase a₀).prod id := by
    unfold S
    rw [prod_product]
    apply prod_congr rfl
    intro a ha
    simpa [h,splitLabel,mul_comm] using (split a (mem_of_mem_erase ha)).symm
  have source : A.prod id = a₀*(C.prod h)*P.prod := by
    rw [show P.prod=R.prod h by exact prod_map_toList R h, mul_assoc,prodCR,prodS]
    exact (mul_prod_erase A id ha₀).symm
  have primeP : ∀ p∈P,p.Prime := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact (mem_filter.mp (mem_toList.mp hi)).2
  have plen : P.length=R.card := by simp [P]
  letI : LinearOrder C := LinearOrder.lift' (Fintype.equivFin C) (Fintype.equivFin C).injective
  let label : C→ℕ := fun i=>h i.val
  have countEq (k : ℕ) :
      ((univ : Finset C).filter (fun i=>label i=k)).card =
        (C.filter (fun i=>h i=k)).card := by
    apply card_bij (fun i _=>i.val)
    · intro i hi
      exact mem_filter.mpr ⟨i.property,(mem_filter.mp hi).2⟩
    · intro i hi j hj eq
      exact Subtype.ext eq
    · intro i hi
      exact ⟨⟨i,(mem_filter.mp hi).1⟩,mem_filter.mpr
        ⟨mem_univ _,(mem_filter.mp hi).2⟩,rfl⟩
  obtain ⟨b₀,hb₀⟩ := card_pos.mp (interval_multiple_capacity s M a₀ 1
    (lt_of_lt_of_le (by decide : 0<2) (bounds a₀ ha₀).1) (by simpa using (bounds a₀ ha₀).2))
  have mp : 0<M := by omega
  apply tau_le_rare_repeat_cover A label s M b₀ a₀ K P mp kn
    (fun a ha=>⟨lt_of_lt_of_le (by decide : 0<2) (bounds a ha).1,(bounds a ha).2⟩)
    (mem_filter.mp hb₀).1 (mem_filter.mp hb₀).2
  · rw [show (∏ i : C,label i)=C.prod h by exact prod_coe_sort C h]
    exact source.dvd
  · rw [Fintype.card_coe C,plen]
    omega
  · exact primeP
  · intro i
    exact ⟨hpos i.val (cs i.property),space i.val i.property⟩
  · intro i p hp hd
    exact cg i.val i.property p hp hd
  · intro k
    rw [countEq k]
    exact mult k
  · intro i
    exact small i.val i.property


set_option maxHeartbeats 1500000 in
/-- Direct two-block covering criterion for any rank, using the exact row gcd budget. -/
theorem tau_le_gcd_budget_split (A : Finset ℕ) (s M a₀ : ℕ) (u v : ℕ→ℕ)
    (ha₀ : a₀∈A) (large : 64≤M)
    (bounds : ∀ a∈A,2≤a ∧ a≤M)
    (split : ∀ a∈A,a=u a*v a)
    (greedy : ∀ a∈A,∀ h∈[u a,v a],∀ p,p.Prime→p∣h→h^2≤a*p)
    (rowBudget : ∀ i∈compositeOccurrences A a₀ u v,
      (∑ j∈(compositeOccurrences A a₀ u v).filter
        (fun j=>1<(splitLabel u v i).gcd (splitLabel u v j)),
          ((splitLabel u v i).gcd (splitLabel u v j):ℝ))≤(M:ℝ)/64) :
    tau A (window s M) ≤ 2*A.card-1 := by
  classical
  let S := (A.erase a₀) ×ˢ (univ : Finset Bool)
  let h := splitLabel u v
  let C := compositeOccurrences A a₀ u v
  let R := S.filter (fun i=>(h i).Prime)
  let P := R.toList.map h
  have ac (i : ℕ×Bool) (hi : i∈S) : i.1∈A :=
    mem_of_mem_erase (mem_product.mp hi).1
  have hb (i : ℕ×Bool) (hi : i∈S) : h i∈[u i.1,v i.1] := by
    cases e : i.2 <;> simp [h,splitLabel,e]
  have hpos (i : ℕ×Bool) (hi : i∈S) : 0<h i := by
    have hp : 0<u i.1*v i.1 := by
      rw [← split i.1 (ac i hi)]
      exact lt_of_lt_of_le (by decide : 0<2) (bounds i.1 (ac i hi)).1
    cases e : i.2
    · simpa [h,splitLabel,e] using Nat.pos_of_mul_pos_left hp
    · simpa [h,splitLabel,e] using Nat.pos_of_mul_pos_right hp
  have cg (i : ℕ×Bool) (hi : i∈C) (p : ℕ) (hp : p.Prime) (hd : p∣h i) :
      (h i)^2≤M*p := by
    have hs : i∈S := (mem_filter.mp hi).1
    exact (greedy i.1 (ac i hs) (h i) (hb i hs) p hp hd).trans
      (Nat.mul_le_mul_right p (bounds i.1 (ac i hs)).2)
  have space (i : ℕ×Bool) (hi : i∈C) : 4*h i≤M := by
    have data := (mem_filter.mp hi).2
    have cube := composite_label_cube data.1 data.2 (cg i hi)
    by_contra! bad
    have strict : M^3 < (4*h i)^3 := Nat.pow_lt_pow_left bad (by decide)
    have le : 64*M^2≤M^3 := by
      calc
        _ ≤ M*M^2 := Nat.mul_le_mul_right _ large
        _ = _ := by ring
    nlinarith only [cube,strict,le]
  have dis : Disjoint C R := disjoint_left.mpr (fun i hi hr=>
    (mem_filter.mp hi).2.2 (mem_filter.mp hr).2)
  have cs : C⊆S := filter_subset _ _
  have rs : R⊆S := filter_subset _ _
  have count : C.card+R.card≤S.card := by
    rw [← card_union_of_disjoint dis]
    exact card_le_card (union_subset cs rs)
  have total : S.card+1=2*A.card-1 := by
    have ap := card_pos.mpr (show A.Nonempty from ⟨a₀,ha₀⟩)
    simp [S,card_erase_of_mem ha₀]
    omega
  have prodCR : C.prod h * R.prod h = S.prod h := by
    rw [← prod_union dis]
    apply prod_subset (union_subset cs rs)
    intro i hi hn
    change h i = 1
    by_cases le : h i ≤ 1
    · exact Nat.le_antisymm le (Nat.succ_le_of_lt (hpos i hi))
    · have gt : 1 < h i := lt_of_not_ge le
      exfalso
      by_cases prime : (h i).Prime
      · exact hn (mem_union_right _ (mem_filter.mpr ⟨hi,prime⟩))
      · exact hn (mem_union_left _ (mem_filter.mpr ⟨hi,gt,prime⟩))
  have prodS : S.prod h = (A.erase a₀).prod id := by
    unfold S
    rw [prod_product]
    apply prod_congr rfl
    intro a ha
    simpa [h,splitLabel,mul_comm] using (split a (mem_of_mem_erase ha)).symm
  have source : A.prod id = a₀*(C.prod h)*P.prod := by
    rw [show P.prod=R.prod h by exact prod_map_toList R h, mul_assoc,prodCR,prodS]
    exact (mul_prod_erase A id ha₀).symm
  have primeP : ∀ p∈P,p.Prime := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    exact (mem_filter.mp (mem_toList.mp hi)).2
  have plen : P.length=R.card := by simp [P]
  letI : LinearOrder C := LinearOrder.lift' (Fintype.equivFin C) (Fintype.equivFin C).injective
  let label : C→ℕ := fun i=>h i.val
  obtain ⟨b₀,hb₀⟩ := card_pos.mp (interval_multiple_capacity s M a₀ 1
    (lt_of_lt_of_le (by decide : 0<2) (bounds a₀ ha₀).1) (by simpa using (bounds a₀ ha₀).2))
  have mp : 0<M := by omega
  have row (i : C) :
      (∑ j∈(univ : Finset C).filter (fun j=>1<(label i).gcd (label j)),
        ((label i).gcd (label j):ℝ))≤(M:ℝ)/64 := by
    rw [sum_filter,show (∑ j : C, if 1<(label i).gcd (label j) then
      ((label i).gcd (label j):ℝ) else 0) =
      ∑ j∈C, if 1<(h i.val).gcd (h j) then ((h i.val).gcd (h j):ℝ) else 0
      by exact sum_coe_sort C (fun j=>if 1<(h i.val).gcd (h j) then
        ((h i.val).gcd (h j):ℝ) else 0),← sum_filter]
    exact rowBudget i.val i.property
  obtain ⟨point,place,cp⟩ := gcd_budget_placement label s M b₀ mp
    (fun i=>⟨hpos i.val (cs i.property),space i.val i.property⟩)
    (fun i p hp hd=>cg i.val i.property p hp hd) row
  apply tau_le_coprime_assignment A s M b₀ a₀ (univ : Finset C) label point P
    (fun a ha=>⟨lt_of_lt_of_le (by decide : 0<2) (bounds a ha).1,(bounds a ha).2⟩)
    (mem_filter.mp hb₀).1 (mem_filter.mp hb₀).2
  · intro i _
    have hp := mem_erase.mp (place i)
    exact ⟨(mem_filter.mp hp.2).1,hp.1,(mem_filter.mp hp.2).2⟩
  · intro i _ j _ ne eq
    exact cp i j ne eq
  · rw [show (∏ i : C,label i)=C.prod h by exact prod_coe_sort C h]
    exact source.dvd
  · rw [card_univ,Fintype.card_coe C,plen]
    omega
  · exact primeP


end Erdos708
