import Erdos708.LowMomentCompletion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators

namespace Erdos708
open Finset

private theorem occupancy_prod_bounds {ι : Type*} (S : Finset ι) (p : ι → ℝ)
    (hp : ∀ i ∈ S, 0≤p i ∧ p i≤1) :
    let l := ∑ i∈S,p i
    let q := ∏ i∈S,(1-p i)
    0≤q ∧ q≤1 ∧ 0≤l-1+q ∧ (1+l)*q≤1 ∧
      l^2-(∑ i∈S,(p i)^2)≤2*(1+l)*(l-1+q) := by
  classical
  induction S using Finset.induction_on with
  | empty => norm_num
  | @insert i S fresh ih =>
    have ip := hp i (mem_insert_self ..)
    have hp' : ∀ j∈S,0≤p j ∧ p j≤1 :=
      fun j hj=>hp j (mem_insert_of_mem hj)
    obtain ⟨qn,q1,loss,prod,pair⟩ := ih hp'
    dsimp only at qn q1 loss prod pair ⊢
    rw [sum_insert fresh,prod_insert fresh,sum_insert fresh]
    let a := p i
    let l := ∑ j∈S,p j
    let q := ∏ j∈S,(1-p j)
    let z := ∑ j∈S,(p j)^2
    change 0≤(1-a)*q ∧ (1-a)*q≤1 ∧ 0≤a+l-1+(1-a)*q ∧
      (1+(a+l))*((1-a)*q)≤1 ∧
      (a+l)^2-(a^2+z)≤2*(1+(a+l))*(a+l-1+(1-a)*q)
    have an : 0≤a := ip.1
    have a1 : a≤1 := ip.2
    have ln : 0≤l := sum_nonneg (fun j hj=>(hp' j hj).1)
    have miss : l≤(1+l)*(1-q) := by
      change (1+l)*q≤1 at prod
      nlinarith only [prod]
    have eq : a+l-1+(1-a)*q = (l-1+q)+a*(1-q) := by ring
    have qp : 0≤1-q := sub_nonneg.mpr q1
    refine ⟨mul_nonneg (sub_nonneg.mpr a1) qn,?_,?_,?_,?_⟩
    · exact (mul_le_of_le_one_left qn (by linarith)).trans q1
    · rw [eq]
      exact add_nonneg loss (mul_nonneg an qp)
    · calc
        _ = (1+l-a*(l+a))*q := by ring
        _ ≤ (1+l)*q :=
          mul_le_mul_of_nonneg_right (sub_le_self _ (mul_nonneg an (add_nonneg ln an))) qn
        _ ≤ 1 := prod
    · rw [eq]
      change l^2-z≤2*(1+l)*(l-1+q) at pair
      change 0≤l-1+q at loss
      have m := mul_le_mul_of_nonneg_left miss (show 0≤2*a by positivity)
      have m1 := mul_nonneg an loss
      have m2 := mul_nonneg (sq_nonneg a) qp
      nlinarith only [pair,m,m1,m2]

/-- Section 3 of the group-deficit report: for independent list
assignments, the expected number of duplicated placements has a
uniform positive linear lower bound in a crowded bank. This finite
bound uses only the probability table and avoids any asymptotic
approximation to the exponential occupancy formula. -/
theorem independent_occupancy_loss {ι β : Type*} (S : Finset ι) (B : Finset β)
    (p : ι → β → ℝ) (η : ℝ) (en : 0≤η) (bn : B.Nonempty)
    (hp : ∀ i∈S,∀ b∈B,0≤p i b ∧ p i b≤1 ∧ p i b≤η)
    (mass : ∀ i∈S,∑ b∈B,p i b=1) :
    (S.card:ℝ) - (∑ b∈B, (1-∏ i∈S,(1-p i b))) ≥
      (S.card:ℝ)^2/(2*((B.card:ℝ)+S.card))-η*S.card/2 := by
  classical
  let N : ℝ := S.card
  let H : ℝ := B.card
  let D := H+N
  let l := fun b => ∑ i∈S,p i b
  let q := fun b => ∏ i∈S,(1-p i b)
  have hn : 0<H := by dsimp [H]; exact_mod_cast card_pos.mpr bn
  have nn : 0≤N := by dsimp [N]; positivity
  have dp : 0<D := add_pos_of_pos_of_nonneg hn nn
  have ln (b : β) (hb : b∈B) : 0≤l b :=
    sum_nonneg (fun i hi=>(hp i hi b hb).1)
  have total : ∑ b∈B,l b=N := by
    dsimp only [l,N]
    rw [sum_comm]
    calc
      _ = ∑ i∈S,(1:ℝ) := sum_congr rfl mass
      _ = _ := by simp
  have each (b : β) (hb : b∈B) :
      (l b)^2/(1+l b) ≤ 2*(l b-1+q b)+η*l b := by
    have z := occupancy_prod_bounds S (fun i=>p i b)
      (fun i hi=>⟨(hp i hi b hb).1,(hp i hi b hb).2.1⟩)
    dsimp only at z
    have pair : (l b)^2-(∑ i∈S,(p i b)^2)≤2*(1+l b)*(l b-1+q b) := z.2.2.2.2
    have sqsum : (∑ i∈S,(p i b)^2)≤η*l b := by
      dsimp only [l]
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have h := hp i hi b hb
      simpa [pow_two,mul_comm] using mul_le_mul_of_nonneg_left h.2.2 h.1
    apply (div_le_iff₀ (by linarith [ln b hb])).mpr
    have e := mul_nonneg (mul_nonneg en (ln b hb)) (ln b hb)
    nlinarith only [pair,sqsum,e]
  have tangent (b : β) (hb : b∈B) :
      (N*(2*H+N)*l b-N^2)/D^2≤(l b)^2/(1+l b) := by
    apply (div_le_div_iff₀ (by positivity : 0<D^2) (by linarith [ln b hb])).mpr
    dsimp only [D]
    nlinarith only [sq_nonneg (H*l b-N)]
  have tangSum : N^2/D≤∑ b∈B,(l b)^2/(1+l b) := by
    calc
      _ = ∑ b∈B,(N*(2*H+N)*l b-N^2)/D^2 := by
        simp only [div_eq_mul_inv,← sum_mul,sum_sub_distrib,← mul_sum,total,
          sum_const,nsmul_eq_mul]
        change N^2*D⁻¹=(N*(2*H+N)*N-H*N^2)*(D^2)⁻¹
        have de : D=H+N := rfl
        field_simp [dp.ne']
        rw [de]
        ring
      _ ≤ _ := sum_le_sum tangent
  have sumloss : (∑ b∈B,(l b-1+q b))=N-(∑ b∈B,(1-q b)) := by
    simp only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,total]
    ring
  have upper : (∑ b∈B,(l b)^2/(1+l b))≤
      2*(N-∑ b∈B,(1-q b))+η*N := by
    have h := sum_le_sum each
    rw [sum_add_distrib,← mul_sum,← mul_sum,sumloss,total] at h
    exact h
  have h := tangSum.trans upper
  have iden : N^2/(2*D)=(N^2/D)/2 := by ring
  change N-(∑ b∈B,(1-q b))≥N^2/(2*D)-η*N/2
  rw [iden]
  linarith only [h]

set_option maxHeartbeats 900000 in
/-- The occupancy-loss estimate for the actual uniform product of finite
lists. The expectation is a finite average over all assignments, not an
assumed probability table. Each list is contained in the common bank B. -/
theorem independent_list_expected_loss {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (V : ι → Finset β) (B : Finset β) (η : ℝ)
    (en : 0 ≤ η) (bn : B.Nonempty)
    (ne : ∀ i, (V i).Nonempty) (sub : ∀ i, V i ⊆ B)
    (atom : ∀ i, 1/((V i).card:ℝ) ≤ η) :
    let Ω := Fintype.piFinset V
    (Fintype.card ι:ℝ) -
      (∑ a∈Ω, (((univ : Finset ι).image a).card:ℝ))/Ω.card ≥
      (Fintype.card ι:ℝ)^2/(2*((B.card:ℝ)+Fintype.card ι)) -
        η*Fintype.card ι/2 := by
  classical
  let Ω := Fintype.piFinset V
  let p := fun i b => if b∈V i then (1:ℝ)/(V i).card else 0
  have pos (i : ι) : (0:ℝ)<(V i).card := by exact_mod_cast card_pos.mpr (ne i)
  have op : (0:ℝ)<Ω.card := by
    exact_mod_cast card_pos.mpr (Fintype.piFinset_nonempty.mpr ne)
  have size : (Ω.card:ℝ) = ∏ i, ((V i).card:ℝ) := by
    exact_mod_cast Fintype.card_piFinset V
  have emptyProb (b : β) :
      ((Ω.filter (fun a=>∀ i,a i≠b)).card:ℝ)/Ω.card =
        ∏ i,(1-p i b) := by
    have eq : Ω.filter (fun a=>∀ i,a i≠b) =
        Fintype.piFinset (fun i=>(V i).erase b) := by
      ext a
      simp only [Ω,mem_filter,Fintype.mem_piFinset,mem_erase]
      constructor
      · rintro ⟨h,h'⟩ i
        exact ⟨h' i,h i⟩
      · intro h
        exact ⟨fun i=>(h i).2,fun i=>(h i).1⟩
    have sz : ((Ω.filter (fun a=>∀ i,a i≠b)).card:ℝ) =
        ∏ i, (((V i).erase b).card:ℝ) := by
      rw [eq]
      exact_mod_cast Fintype.card_piFinset (fun i=>(V i).erase b)
    rw [sz,size,← Finset.prod_div_distrib]
    apply prod_congr rfl
    intro i hi
    by_cases hb : b∈V i
    · have h := card_pos.mpr (ne i)
      rw [card_erase_of_mem hb,Nat.cast_sub (by omega),Nat.cast_one,
        sub_div,div_self (pos i).ne']
      simp [p,hb]
    · simp [p,hb,erase_eq_of_not_mem hb,(pos i).ne']
  have obs (a : ι→β) (ha : a∈Ω) :
      (((univ : Finset ι).image a).card:ℝ) =
        ∑ b∈B, if b∈(univ : Finset ι).image a then (1:ℝ) else 0 := by
    have inc : (univ : Finset ι).image a ⊆ B := by
      intro b hb
      obtain ⟨i,_,rfl⟩ := mem_image.mp hb
      exact sub i (Fintype.mem_piFinset.mp ha i)
    have eq : B.filter (fun b=>b∈(univ : Finset ι).image a) =
        (univ : Finset ι).image a := by
      ext b
      exact ⟨fun hb=>(mem_filter.mp hb).2,fun hb=>mem_filter.mpr ⟨inc hb,hb⟩⟩
    rw [← sum_filter,eq]
    simp
  have count (b : β) :
      (∑ a∈Ω,if b∈(univ : Finset ι).image a then (1:ℝ) else 0) =
        (Ω.card:ℝ)-((Ω.filter (fun a=>∀ i,a i≠b)).card:ℝ) := by
    have h : (∑ a∈Ω,if b∈(univ : Finset ι).image a then (1:ℝ) else 0) +
        (∑ a∈Ω,if ∀ i,a i≠b then (1:ℝ) else 0) = Ω.card := by
      rw [← sum_add_distrib]
      calc
        _ = ∑ _a∈Ω,(1:ℝ) := by
          apply sum_congr rfl
          intro a ha
          by_cases e : b∈(univ : Finset ι).image a
          · obtain ⟨i,_,ie⟩ := mem_image.mp e
            have h : ¬∀ j,a j≠b := fun h=>h i ie
            simp [e,h]
          · have h : ∀ i,a i≠b := fun i ie=>e (mem_image.mpr ⟨i,mem_univ _,ie⟩)
            simp [e,h]
        _ = _ := by simp
    have hc : (∑ a∈Ω,if ∀ i,a i≠b then (1:ℝ) else 0) =
        ((Ω.filter (fun a=>∀ i,a i≠b)).card:ℝ) := by
      rw [← sum_filter]
      simp
    rw [hc] at h
    linarith only [h]
  have exp :
      (∑ a∈Ω,(((univ : Finset ι).image a).card:ℝ))/Ω.card =
        ∑ b∈B,(1-∏ i,(1-p i b)) := by
    calc
      _ = (∑ a∈Ω,∑ b∈B,if b∈(univ : Finset ι).image a then (1:ℝ) else 0)/Ω.card := by
        rw [show (∑ a∈Ω,(((univ : Finset ι).image a).card:ℝ)) =
          ∑ a∈Ω,∑ b∈B,if b∈(univ : Finset ι).image a then (1:ℝ) else 0 from sum_congr rfl obs]
      _ = ∑ b∈B,(∑ a∈Ω,if b∈(univ : Finset ι).image a then (1:ℝ) else 0)/Ω.card := by
        rw [sum_comm]
        simp only [div_eq_mul_inv,Finset.sum_mul]
      _ = _ := by
        apply sum_congr rfl
        intro b hb
        rw [count b,sub_div,div_self op.ne',emptyProb b]
  have prob (i : ι) (hi : i∈(univ : Finset ι)) (b : β) (hb : b∈B) :
      0≤p i b ∧ p i b≤1 ∧ p i b≤η := by
    by_cases h : b∈V i
    · simp only [p,if_pos h]
      have one : (1:ℝ)≤(V i).card := by exact_mod_cast card_pos.mpr (ne i)
      exact ⟨by positivity,(div_le_one (pos i)).mpr one,atom i⟩
    · simp [p,h,en]
  have mass (i : ι) (hi : i∈(univ : Finset ι)) : ∑ b∈B,p i b=1 := by
    have eq : B.filter (fun b=>b∈V i)=V i := by
      ext b
      exact ⟨fun h=>(mem_filter.mp h).2,fun h=>mem_filter.mpr ⟨sub i h,h⟩⟩
    change (∑ b∈B,if b∈V i then (1:ℝ)/(V i).card else 0)=1
    rw [← sum_filter,eq]
    simp [sum_const,nsmul_eq_mul,div_eq_mul_inv,(pos i).ne']
  have h := independent_occupancy_loss (univ : Finset ι) B p η en bn prob mass
  rw [← exp] at h
  simpa only [card_univ] using h

/-- The actual group correction of §2, summed over occupied points.
Each level is counted by its multiplicity of source occurrences. -/
noncomputable def assignmentCorrection {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (a : ι → β) (L : Finset ℕ) (hasLevel : ι → ℕ → Bool) : ℝ :=
  ∑ b ∈ (univ : Finset ι).image a,
    ((∑ q ∈ L, max (((univ : Finset ι).filter
      (fun i => a i = b ∧ hasLevel i q = true)).card - (1:ℝ)) 0) -
      (((univ : Finset ι).filter (fun i => a i = b)).card - (1:ℝ)))

private theorem correction_common_levels {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (a : ι → β) (L C : Finset ℕ) (hasLevel : ι → ℕ → Bool)
    (inc : C ⊆ L) (common : ∀ q ∈ C, ∀ i, hasLevel i q = true) :
    ((C.card:ℝ)-1)*((Fintype.card ι:ℝ)-((univ : Finset ι).image a).card) ≤
      assignmentCorrection a L hasLevel := by
  classical
  let Z := (univ : Finset ι).image a
  let S := fun b => (univ : Finset ι).filter (fun i => a i = b)
  have fibre : (∑ b∈Z, ((S b).card:ℝ)) = Fintype.card ι := by
    have h := (card_eq_sum_card_image a (univ : Finset ι)).symm
    exact_mod_cast (by simpa [Z,S] using h :
      (∑ b∈Z,(S b).card) = Fintype.card ι)
  have eq : (∑ b∈Z, (((S b).card:ℝ)-1)) = (Fintype.card ι:ℝ)-Z.card := by
    rw [sum_sub_distrib,fibre]
    simp
  rw [← eq,mul_sum]
  unfold assignmentCorrection
  apply sum_le_sum
  intro b hb
  have nonempty : (S b).Nonempty := by
    obtain ⟨i,hi,e⟩ := mem_image.mp hb
    exact ⟨i,mem_filter.mpr ⟨hi,e⟩⟩
  have one : (1:ℝ)≤(S b).card := by exact_mod_cast card_pos.mpr nonempty
  let f := fun q : ℕ => max (((univ : Finset ι).filter
    (fun i=>a i=b ∧ hasLevel i q=true)).card - (1:ℝ)) 0
  have each (q : ℕ) (hq : q∈C) : f q = (S b).card - (1:ℝ) := by
    have e : (univ : Finset ι).filter (fun i=>a i=b ∧ hasLevel i q=true) = S b := by
      ext i
      simp [S,common q hq i]
    simp only [f,e,max_eq_left (sub_nonneg.mpr one)]
  have h : (C.card:ℝ)*((S b).card-1) ≤ ∑ q∈L,f q := by
    calc
      _ = ∑ q∈C,f q := by rw [sum_congr rfl each]; simp [nsmul_eq_mul] <;> ring
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg inc (fun q _ _=>le_max_right _ _)
  change ((C.card:ℝ)-1)*((S b).card-1) ≤
    (∑ q∈L,f q)-((S b).card-1)
  nlinarith only [h]

/-- The finite expectation lower bound of §3 for actual group
corrections, including the savings in the number of occupied points. -/
theorem independent_group_correction_lower {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq β] (V : ι → Finset β) (B : Finset β) (η : ℝ)
    (L C : Finset ℕ) (hasLevel : ι → ℕ → Bool)
    (en : 0≤η) (bn : B.Nonempty) (ne : ∀ i,(V i).Nonempty)
    (sub : ∀ i,V i⊆B) (atom : ∀ i,1/((V i).card:ℝ)≤η)
    (cn : C.Nonempty) (inc : C⊆L) (common : ∀ q∈C,∀ i,hasLevel i q=true) :
    let Ω := Fintype.piFinset V
    ((C.card:ℝ)-1)*
      ((Fintype.card ι:ℝ)^2/(2*((B.card:ℝ)+Fintype.card ι)) -
        η*Fintype.card ι/2) ≤
      (∑ a∈Ω,assignmentCorrection a L hasLevel)/Ω.card := by
  classical
  let Ω := Fintype.piFinset V
  let c := (C.card:ℝ)-1
  have nonneg : 0≤c := sub_nonneg.mpr (by exact_mod_cast card_pos.mpr cn)
  have op : (0:ℝ)<Ω.card := by
    exact_mod_cast card_pos.mpr (Fintype.piFinset_nonempty.mpr ne)
  have h := independent_list_expected_loss V B η en bn ne sub atom
  dsimp only at h
  change c * _ ≤ _
  apply (mul_le_mul_of_nonneg_left h nonneg).trans
  have total := sum_le_sum (s:=Ω) (fun a _=>correction_common_levels a L C hasLevel inc common)
  have e : (∑ a∈Ω,c*((Fintype.card ι:ℝ)-((univ : Finset ι).image a).card)) =
      c*((Ω.card:ℝ)*Fintype.card ι -
        ∑ a∈Ω,(((univ : Finset ι).image a).card:ℝ)) := by
    rw [← mul_sum,sum_sub_distrib]
    simp [nsmul_eq_mul]
  have q := div_le_div_of_nonneg_right total op.le
  change (∑ a∈Ω,c*((Fintype.card ι:ℝ)-((univ : Finset ι).image a).card))/Ω.card ≤ _ at q
  have cancel : ((Ω.card:ℝ)*Fintype.card ι)/Ω.card = Fintype.card ι := by
    field_simp [op.ne']
  rw [e,mul_div_assoc,sub_div,cancel] at q
  exact q

end Erdos708
