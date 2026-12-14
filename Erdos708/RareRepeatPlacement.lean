import Erdos708.RareRepeatBudget
import Erdos708.IndependentListLLL
import Erdos708.Factors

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
/-- Rare repeated labels satisfy the actual local-lemma assignment
criterion of §4, with the original constant 1/64. All placed
composites sharing a point are pairwise coprime. -/
theorem rare_repeat_placement {ι : Type*} [Fintype ι] [LinearOrder ι]
    (label : ι→ℕ) (s M b : ℕ) (K : ℝ) (mp : 0<M) (kn : 0≤K)
    (bounds : ∀ i,0<label i ∧ 4*label i≤M)
    (greedy : ∀ i p,p.Prime→p∣label i→(label i)^2≤M*p)
    (mult : ∀ h : ℕ,(h:ℝ)*((univ : Finset ι).filter (fun i=>label i=h)).card≤K)
    (small : ∀ i,K*((label i).divisors.card:ℝ)*(1+Real.log M)≤(M:ℝ)/64) :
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
    have h := rare_repeat_gcd_budget (univ : Finset ι) label M (label i) K mp
      (bounds i).1 kn (fun j _=>⟨(bounds j).1,by have := (bounds j).2; omega⟩) mult
    calc
      _ = 8*(∑ j∈(univ : Finset ι).filter (fun j=>1<(label i).gcd (label j)),
          ((label i).gcd (label j):ℝ))/M := by simp [p,div_eq_mul_inv,← sum_mul,← mul_sum]
      _ ≤ 8*(K*((label i).divisors.card:ℝ)*(1+Real.log M))/M :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) mr.le
      _ ≤ _ := (div_le_iff₀ mr).mpr (by linarith [small i])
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
         exact False.elim ((not_lt_of_ge h₁.le) (eq ▸ h₂))
      · have en : e.1≠i := fun eq=>el.ne (eq.trans e2.symm)
        have eq : e.1=f.2 := by simpa [other,en,f1] using same
        have h₁ : i < f.2 := by simpa only [f1] using fl
         have h₂ : e.1 < i := by simpa only [e2] using el
         exact False.elim ((not_lt_of_ge h₁.le) (eq ▸ h₂))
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

end Erdos708
