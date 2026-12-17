import Erdos708.IndependentObstruction
import Erdos708.IndependentOccupancy
import Erdos708.RareRepeatPlacement

namespace Erdos708
open Finset
noncomputable section

def obstructionFamily (P : Finset ℕ) (T B : ℕ) : Finset ℕ :=
  insert 3 (obstructionSource P T (2^B))

def obstructionMax (P : Finset ℕ) (T B : ℕ) : ℕ :=
  (obstructionFamily P T B).sup id

abbrev ObstructionIndex (P : Finset ℕ) (T B : ℕ) :=
  ↥(obstructionRows P T (2^B))

def obstructionLabel {P : Finset ℕ} {T B : ℕ} (i : ObstructionIndex P T B) : ℕ :=
  2^B*i.val.2

def obstructionLists (P : Finset ℕ) (T B : ℕ) (i : ObstructionIndex P T B) :
    Finset ℕ :=
  reservedMultipleList 0 (obstructionMax P T B) (obstructionLabel i) 3

def obstructionLevels (M : ℕ) : Finset ℕ :=
  ((primesTo M).sigma (exponentsTo M)).image (fun i=>i.1^i.2)

def obstructionExpectation (P : Finset ℕ) (T B : ℕ) : ℝ :=
  let Ω := Fintype.piFinset (obstructionLists P T B)
  (∑ a∈Ω,assignmentCorrection a (obstructionLevels (obstructionMax P T B))
    (fun i q=>decide (q∣obstructionLabel i)))/Ω.card

/-- Actual arithmetic bank and actual prime-power levels in §3.
The only input beyond the construction is a bound on the cofactor
size, to be supplied by the prime band. The maximum is the true
maximum of the distinct source family with the reserved modulus 3. -/
theorem obstruction_actual_expectation (P : Finset ℕ) (T B H : ℕ)
    (bt : 2≤B) (tt : 6≤T) (prime : ∀ p∈P,p.Prime)
    (large : ∀ p∈P,T<p^2)
    (rows : (obstructionRows P T (2^B)).Nonempty)
    (cap : ∀ i∈obstructionRows P T (2^B), 2^B*i.2≤H)
    (room : 8*H≤T) :
    let A := obstructionFamily P T B
    let M := obstructionMax P T B
    let N := (obstructionRows P T (2^B)).card
    T/2<M ∧ M≤T ∧ A.card=N+1 ∧
      (∀ a∈A,2≤a ∧ a≤M) ∧
      (N:ℝ)≤(M:ℝ)/(2^B:ℕ)+1 ∧
      ((B:ℝ)-1)*((N:ℝ)^2/(2*((M:ℝ)/(2^B:ℕ)+1+N))-
        ((2:ℝ)*H/M)*N/2) ≤ obstructionExpectation P T B := by
  classical
  let d : ℕ := 2^B
  let S := obstructionRows P T d
  let D := obstructionSource P T d
  let A := obstructionFamily P T B
  let M := obstructionMax P T B
  let N := S.card
  have dp : 0<d := by positivity
  have rp (i : S) := obstruction_row_split P T d dp prime large i.val i.property
  have lower : T/2<M := by
    obtain ⟨i,hi⟩ := rows
    have h := rp ⟨i,hi⟩
    have mem : i.1*(d*i.2)∈A := mem_insert_of_mem h.2.2.2.1
    exact h.2.2.2.2.1.trans_le (le_sup (f:=id) mem)
  have upper : M≤T := by
    change A.sup id ≤ T
    apply Finset.sup_le
    intro a ha
    rcases mem_insert.mp ha with rfl|ha
    · change 3≤T
      omega
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
      simpa [Nat.mul_assoc] using (rp ⟨i,hi⟩).2.2.2.2.2
  have mp : 0<M := by omega
  have mpr : (0:ℝ)<M := by exact_mod_cast mp
  have dr : (0:ℝ)<d := by exact_mod_cast dp
  have sn : 0<N := card_pos.mpr rows
  have sourceD (a : ℕ) (ha : a∈D) : T/2<a ∧ d∣a := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have h := rp ⟨i,hi⟩
    exact ⟨by simpa [Nat.mul_assoc] using h.2.2.2.2.1,
      by rw [Nat.mul_comm i.1 d,Nat.mul_assoc]; exact dvd_mul_right _ _⟩
  have cardD : D.card=N := by
    rw [obstruction_source_card P T d dp prime large]
    simp [N,S,obstructionRows,card_sigma,Nat.card_Ioc]
  have fresh : 3∉D := fun h=>by have := (sourceD 3 h).1; omega
  have cardA : A.card=N+1 := by
    change (insert 3 D).card=N+1
    rw [card_insert_of_not_mem fresh,cardD]
  have bounds (a : ℕ) (ha : a∈A) : 2≤a ∧ a≤M := by
    refine ⟨?_,le_sup (f:=id) ha⟩
    rcases mem_insert.mp ha with rfl|ha
    · decide
    · have := (sourceD a ha).1
      omega
  let W := (window 0 M).filter (d∣·)
  have Dsub : D⊆W := by
    intro a ha
    have ab := bounds a (mem_insert_of_mem ha)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by simpa using ab.2⟩,(sourceD a ha).2⟩
  have wc : W.card≤M/d+1 := by
    exact (countLevel_window_error 0 M d dp).2
  have wcR : (W.card:ℝ)≤(M:ℝ)/d+1 := by
    have e : ((M/d:ℕ):ℝ)≤(M:ℝ)/d :=
      (le_div_iff₀ dr).mpr (by exact_mod_cast Nat.div_mul_le_self M d)
    have h : (W.card:ℝ)≤((M/d:ℕ):ℝ)+1 := by exact_mod_cast wc
    linarith
  have nw : N≤W.card := by rw [← cardD]; exact card_le_card Dsub
  have wn : W.Nonempty := card_pos.mp (sn.trans_le nw)
  have nr : (0:ℝ)<N := by exact_mod_cast sn
  have nrw : (N:ℝ)≤W.card := by exact_mod_cast nw
  let V := obstructionLists P T B
  let L := obstructionLevels M
  let C := (Icc 1 B).image (fun j=>2^j)
  let η : ℝ := 2*H/M
  have cap' (i : S) : obstructionLabel i≤H := cap i.val i.property
  have hpos (i : S) : 0<obstructionLabel i := by
    change 0<d*i.val.2
    have hu := (mem_Ioc.mp (mem_sigma.mp i.property).2).1
    exact Nat.mul_pos dp (lt_of_le_of_lt (Nat.zero_le _) hu)
  have space (i : S) : 4*obstructionLabel i≤M := by
    have h := Nat.mul_le_mul_left 4 (cap' i)
    omega
  have vlow (i : S) := reserved_multiple_list_lower 0 M (obstructionLabel i) 3 (hpos i) (space i)
  have vpos (i : S) : (0:ℝ)<(V i).card := by
    exact (div_pos mpr (mul_pos (by norm_num) (by exact_mod_cast hpos i))).trans_le (vlow i)
  have vne (i : S) : (V i).Nonempty := card_pos.mp (by exact_mod_cast vpos i)
  have sub (i : S) : V i⊆W := by
    intro b hb
    have data := mem_filter.mp (mem_of_mem_erase hb)
    exact mem_filter.mpr ⟨data.1,(rp i).2.1.trans data.2⟩
  have atom (i : S) : 1/((V i).card:ℝ)≤η := by
    have hr : (0:ℝ)<obstructionLabel i := by exact_mod_cast hpos i
    have lo := (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) hr)).mp (vlow i)
    have hh : (obstructionLabel i:ℝ)≤H := by exact_mod_cast cap' i
    have z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤2)) (vpos i).le
    apply (div_le_iff₀ (vpos i)).mpr
    dsimp [η]
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ mpr).mpr
    calc
      (1:ℝ)*M = M := one_mul _
      _ ≤ (V i).card*(2*obstructionLabel i) := lo
      _ = (2*obstructionLabel i)*(V i).card := by ring
      _ ≤ (2*H)*(V i).card := z
  have ccard : C.card=B := by
    rw [card_image_of_injective _ (fun a b h=> by
      rcases lt_trichotomy a b with l|e|l
      · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) l)) h)
      · exact e
      · exact False.elim ((Nat.ne_of_lt (Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) l)) h.symm))]
    simp
  have cn : C.Nonempty := card_pos.mp (by rw [ccard]; omega)
  have dm : d≤M := by
    obtain ⟨a,ha⟩ := rows
    have p := rp ⟨a,ha⟩
    have ha' := bounds _ (mem_insert_of_mem p.2.2.2.1)
    have hd : d∣a.1*(d*a.2) := p.2.1.trans (dvd_mul_left _ _)
    exact (Nat.le_of_dvd (lt_of_le_of_lt (Nat.zero_le _) p.2.2.2.2.1) hd).trans ha'.2
  have inc : C⊆L := by
    intro q hq
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    have j1 := (mem_Icc.mp hj).1
    have jb := (mem_Icc.mp hj).2
    have powle : 2^j≤M := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) jb).trans dm
    have twoM : 2≤M := (Nat.le_pow (by omega : 0<j)).trans powle
    have jm : j≤M := (Nat.lt_two_pow_self : j<2^j).le.trans powle
    have pm : 2∈primesTo M := mem_filter.mpr ⟨mem_range.mpr (by omega),by decide⟩
    have jm' : j∈exponentsTo M 2 := mem_filter.mpr ⟨mem_Icc.mpr ⟨j1,jm⟩,powle⟩
    exact mem_image.mpr ⟨⟨2,j⟩,mem_sigma.mpr ⟨pm,jm'⟩,rfl⟩
  have common : ∀ q∈C,∀ i : S, (decide (q∣obstructionLabel i))=true := by
    intro q hq i
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
    exact decide_eq_true ((pow_dvd_pow 2 (mem_Icc.mp hj).2).trans (rp i).2.1)
  have en : 0≤η := by dsimp [η]; positivity
  have est := independent_group_correction_lower V W η L C
    (fun i q=>decide (q∣obstructionLabel i)) en wn vne sub atom cn inc common
  dsimp only at est
  rw [ccard,Fintype.card_coe] at est
  have den : (0:ℝ)<2*((W.card:ℝ)+N) := by positivity
  have frac := div_le_div_of_nonneg_left (sq_nonneg (N:ℝ)) den
    (by linarith only [wcR] : 2*((W.card:ℝ)+N)≤2*((M:ℝ)/d+1+N))
  have h := mul_le_mul_of_nonneg_left (sub_le_sub_right frac (η*N/2))
    (by exact sub_nonneg.mpr (by exact_mod_cast (show 1≤B by omega)) : 0≤(B:ℝ)-1)
  exact ⟨lower,upper,cardA,bounds,nrw.trans wcR,h.trans est⟩

end
end Erdos708
