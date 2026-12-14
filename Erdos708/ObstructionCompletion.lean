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

/-- Theorem 3.1, with an explicit unbounded subsequence of the original
construction. Both the sparsity and the expected correction are uniform
in the sense of arbitrary prescribed size and sparsity thresholds. -/
theorem independent_assignment_obstruction :
    ∃ c : ℝ, 0<c ∧ ∀ R : ℕ, ∀ ε : ℝ, 0<ε →
      ∃ k : ℕ,
        let P := primesTo (2^(15*k)) \ primesTo (2^(13*k))
        let T := 2^(20*k)
        let B := 2*k
        let A := obstructionFamily P T B
        let M := obstructionMax P T B
        R≤M ∧ A.Nonempty ∧ (∀ a∈A,2≤a ∧ a≤M) ∧
        (A.card:ℝ)≤ε*M ∧
        c*(A.card:ℝ)*Real.log M≤obstructionExpectation P T B := by
  classical
  let a : ℝ := Real.log (15/13)
  have ap : 0<a := Real.log_pos (by norm_num)
  let δ : ℝ := a/8
  have dp : 0<δ := div_pos ap (by norm_num)
  let D : ℝ := 2/δ+1
  have Dp : 0<D := by dsimp [D]; positivity
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨1/(160*D*Real.log 2),by positivity,?_⟩
  intro R ε ep
  obtain ⟨k,hk⟩ := exists_nat_ge
    (2+(R:ℝ)+20/(13*Real.log 2*a)+16/a+16*D+4/ε)
  have kr : (0:ℝ)≤k := Nat.cast_nonneg _
  have k2 : 2≤k := by
    have h : (2:ℝ)≤k := by linarith only [hk,show 0≤(R:ℝ) by positivity,
      show 0≤20/(13*Real.log 2*a) by positivity,show 0≤16/a by positivity,
      show 0≤16*D by positivity,show 0≤4/ε by positivity]
    exact_mod_cast h
  have kR : R≤k := by
    have h : (R:ℝ)≤k := by linarith only [hk,show 0≤20/(13*Real.log 2*a) by positivity,
      show 0≤16/a by positivity,show 0≤16*D by positivity,show 0≤4/ε by positivity]
    exact_mod_cast h
  have klog : 20/(13*Real.log 2*a)≤k := by linarith only [hk,show 0≤(R:ℝ) by positivity,
    show 0≤16/a by positivity,show 0≤16*D by positivity,show 0≤4/ε by positivity]
  have ka : 16/a≤k := by linarith only [hk,show 0≤(R:ℝ) by positivity,
    show 0≤20/(13*Real.log 2*a) by positivity,show 0≤16*D by positivity,show 0≤4/ε by positivity]
  have kD : 16*D≤k := by linarith only [hk,show 0≤(R:ℝ) by positivity,
    show 0≤20/(13*Real.log 2*a) by positivity,show 0≤16/a by positivity,show 0≤4/ε by positivity]
  have ke : 4/ε≤k := by linarith only [hk,show 0≤(R:ℝ) by positivity,
    show 0≤20/(13*Real.log 2*a) by positivity,show 0≤16/a by positivity,show 0≤16*D by positivity]
  let x : ℕ := 2^k
  have xp : 0<x := by dsimp [x]; positivity
  have kx : k≤x := Nat.lt_two_pow_self.le
  have x2 : 2≤x := k2.trans kx
  have xr : (0:ℝ)<x := by exact_mod_cast xp
  have x1 : (1:ℝ)≤x := by exact_mod_cast (show 1≤x by omega)
  have kxr : (k:ℝ)≤x := by exact_mod_cast kx
  let T := x^20
  let B := 2*k
  let H := x^7
  let P := primesTo (x^15) \ primesTo (x^13)
  let d : ℕ := 2^B
  have de : d=x^2 := by dsimp [d,B,x]; rw [← pow_mul,Nat.mul_comm]
  have dr : (0:ℝ)<d := by positivity
  have band (p : ℕ) (hp : p∈P) : p.Prime ∧ x^13<p ∧ p≤x^15 := by
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hp
    obtain ⟨m,pp⟩ := mem_filter.mp h1
    have lo : x^13<p := by
      apply lt_of_not_ge
      intro le
      exact h2 (mem_filter.mpr ⟨mem_range.mpr (by omega),pp⟩)
    exact ⟨pp,lo,by have := mem_range.mp m; omega⟩
  have prime (p : ℕ) (hp : p∈P) := (band p hp).1
  have large (p : ℕ) (hp : p∈P) : T<p^2 := by
    have h : (x^13)^2<p^2 := Nat.pow_lt_pow_left (band p hp).2.1 (by decide)
    rw [← pow_mul] at h
    exact (Nat.pow_le_pow_right xp (by decide : 20≤13*2)).trans_lt h
  have cap (i : Σ _ : ℕ,ℕ) (hi : i∈obstructionRows P T d) : d*i.2≤H := by
    have row := obstruction_row_split P T d (by positivity) prime large i hi
    have p := (band i.1 (mem_sigma.mp hi).1).2.1
    have upper := row.2.2.2.2.2
    apply Nat.le_of_mul_le_mul_left (c:=x^13) _ (by positivity)
    calc
      x^13*(d*i.2)≤i.1*(d*i.2) := Nat.mul_le_mul_right _ p.le
      _ ≤ T := upper
      _ = x^13*H := by dsimp [T,H]; ring
  have room : 8*H≤T := by
    have hx : 8≤x^13 := by
      calc
        _ = 2^3 := by decide
        _ ≤ x^3 := Nat.pow_le_pow_left x2 _
        _ ≤ x^13 := Nat.pow_le_pow_right xp (by decide)
    calc
      _ ≤ x^13*H := Nat.mul_le_mul_right _ hx
      _ = T := by dsimp [T,H]; ring
  have tt : 6≤T := by
    calc
      _ ≤ 2^20 := by decide
      _ ≤ T := Nat.pow_le_pow_left x2 _
  have lx : 0<Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have lp : Real.log (x:ℝ)=(k:ℝ)*Real.log 2 := by dsimp [x]; push_cast; rw [Real.log_pow]
  have logs : Real.log (Real.log ((x^15:ℕ):ℝ))-
      Real.log (Real.log ((x^13:ℕ):ℝ)) = a := by
    push_cast
    rw [Real.log_pow,Real.log_pow,Real.log_mul (by norm_num : (15:ℝ)≠0) lx.ne',
      Real.log_mul (by norm_num : (13:ℝ)≠0) lx.ne']
    dsimp [a]
    rw [Real.log_div (by norm_num : (15:ℝ)≠0) (by norm_num : (13:ℝ)≠0)]
    ring
  have err : 10/Real.log ((x^13:ℕ):ℝ)≤a/2 := by
    have z := (div_le_iff₀ (by positivity : 0<13*Real.log 2*a)).mp klog
    push_cast
    rw [Real.log_pow,lp]
    apply (div_le_iff₀ (by positivity : 0<(13:ℝ)*((k:ℝ)*Real.log 2))).mpr
    nlinarith only [z]
  have ps : primesTo (x^13)⊆primesTo (x^15) := by
    intro p hp
    obtain ⟨b,pp⟩ := mem_filter.mp hp
    have le := Nat.pow_le_pow_right xp (by decide : 13≤15)
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp b; omega),pp⟩
  have mass : a/2≤∑ p∈P,1/(p:ℝ) := by
    have est := prime_reciprocal_band_estimate (x^13) (x^15)
      (x2.trans (Nat.le_pow (by decide : 0<13)))
      (Nat.pow_le_pow_right xp (by decide))
    rw [logs,← sum_sdiff ps] at est
    have h := (abs_le.mp est).1
    linarith only [h,err]
  have pc : P.card≤x^15+1 := by
    exact (card_le_card ((sdiff_subset : P⊆primesTo (x^15)).trans (filter_subset _ _))).trans
      (by simp)
  let S := obstructionRows P T d
  let N := S.card
  have cardN : (obstructionSource P T d).card=N := by
    rw [obstruction_source_card P T d (by positivity) prime large]
    simp [N,S,obstructionRows,card_sigma,Nat.card_Ioc]
  have lower := obstruction_source_lower P T d (by positivity) prime large
  rw [cardN] at lower
  have scale : (T:ℝ)/(2*d)=(x:ℝ)^18/2 := by
    dsimp [T]
    rw [de]
    push_cast
    field_simp [xr.ne']
    ring
  have x15 : (1:ℝ)≤(x:ℝ)^15 := one_le_pow₀ x1
  have x3 : (x:ℝ)≤(x:ℝ)^3 := by
    simpa using pow_le_pow_right₀ x1 (by decide : 1≤3)
  have error : (P.card:ℝ)≤δ*(x:ℝ)^18 := by
    have h : (P.card:ℝ)≤(x:ℝ)^15+1 := by exact_mod_cast pc
    have e := (div_le_iff₀ ap).mp ka
    have ax : 16≤a*(x:ℝ)^3 := by
      calc
        _ ≤ (k:ℝ)*a := e
        _ ≤ (x:ℝ)^3*a := mul_le_mul_of_nonneg_right (kxr.trans x3) ap.le
        _ = _ := by ring
    have q : 2≤δ*(x:ℝ)^3 := by dsimp [δ]; linarith only [ax]
    calc
      _ ≤ (x:ℝ)^15+1 := h
      _ ≤ 2*(x:ℝ)^15 := by linarith only [x15]
      _ ≤ (δ*(x:ℝ)^3)*(x:ℝ)^15 := mul_le_mul_of_nonneg_right q (by positivity)
      _ = _ := by ring
  have nlower : δ*(x:ℝ)^18≤N := by
    have h := mul_le_mul_of_nonneg_left mass (show 0≤(T:ℝ)/(2*d) by positivity)
    rw [scale] at h lower
    dsimp [δ] at error ⊢
    nlinarith only [lower,h,error]
  have np : (0:ℝ)<N := (mul_pos dp (by positivity)).trans_le nlower
  have rows : S.Nonempty := card_pos.mp (by exact_mod_cast np)
  have actual := obstruction_actual_expectation P T B H (by dsimp [B]; omega)
    tt prime large rows cap room
  dsimp only at actual
  let A := obstructionFamily P T B
  let M := obstructionMax P T B
  obtain ⟨ml,mu,ac,ab,nu,expect⟩ := actual
  have mp : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have mlr : (T:ℝ)≤2*M := by exact_mod_cast (show T≤2*M by omega)
  have mr : (M:ℝ)≤T := by exact_mod_cast mu
  have mX : x≤M := by
    have h : 2*x≤T := by
      have z : 2≤x^19 := x2.trans (Nat.le_pow (by decide : 0<19))
      calc
        _ ≤ x^19*x := Nat.mul_le_mul_right _ z
        _ = T := by dsimp [T]; ring
    omega
  have mXr : (x:ℝ)≤M := by exact_mod_cast mX
  have nup : (N:ℝ)≤(M:ℝ)/d+1 := nu
  have bank : (M:ℝ)/d+1≤(2/δ)*(N:ℝ) := by
    have h := div_le_div_of_nonneg_right mr dr.le
    have e : (T:ℝ)/d=(x:ℝ)^18 := by linarith only [scale,show (T:ℝ)/(2*d)=((T:ℝ)/d)/2 by ring]
    rw [e] at h
    have h18 : (1:ℝ)≤(x:ℝ)^18 := one_le_pow₀ x1
    calc
      _ ≤ (x:ℝ)^18+1 := by linarith only [h]
      _ ≤ 2*(x:ℝ)^18 := by linarith only [h18]
      _ ≤ (2/δ)*(N:ℝ) := by
        rw [show (2/δ)*(N:ℝ)=(2*N)/δ by ring]
        exact (le_div_iff₀ dp).mpr (by nlinarith only [nlower])
  have loss : (N:ℝ)/(4*D)≤
      (N:ℝ)^2/(2*((M:ℝ)/d+1+N))-(2*(H:ℝ)/M)*N/2 := by
    have den : (0:ℝ)<2*((M:ℝ)/d+1+N) := by positivity
    have denb : 2*((M:ℝ)/d+1+N)≤2*D*N := by dsimp [D]; nlinarith only [bank]
    have first := div_le_div_of_nonneg_left (sq_nonneg (N:ℝ)) den denb
    have eq : (N:ℝ)^2/(2*D*N)=N/(2*D) := by field_simp [np.ne',Dp.ne']
    rw [eq] at first
    have x13 : (x:ℝ)≤(x:ℝ)^13 := by simpa using pow_le_pow_right₀ x1 (by decide : 1≤13)
    have h : (4:ℝ)*D*(H:ℝ)≤M := by
      have t : 8*D≤(x:ℝ)^13 := by linarith only [kD,kxr,x13,Dp]
      have m := mul_le_mul_of_nonneg_right t (show 0≤(H:ℝ) by positivity)
      have e : (x:ℝ)^13*(H:ℝ)=(T:ℝ) := by dsimp [H,T]; push_cast; ring
      rw [e] at m
      linarith only [m,mlr]
    have eta : (2*(H:ℝ)/M)*N/2≤N/(4*D) := by
      have z : (H:ℝ)/M≤1/(4*D) := by
        apply (div_le_div_iff₀ mp (by positivity : 0<4*D)).mpr
        simpa [mul_comm,mul_left_comm,mul_assoc] using h
      have q := mul_le_mul_of_nonneg_right z np.le
      simpa only [div_mul_eq_mul_div] using (show (2*(H:ℝ)/M)*N/2≤N/(4*D) by
        calc
          _ = ((H:ℝ)/M)*N := by ring
          _ ≤ _ := by simpa [div_mul_eq_mul_div,mul_comm] using q)
    have eq2 : (N:ℝ)/(2*D)=2*(N/(4*D)) := by ring
    linarith only [first,eta,eq2]
  have br : (0:ℝ)≤(B:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1≤B by dsimp [B]; omega))
  have er := (mul_le_mul_of_nonneg_left loss br).trans expect
  have an : (A.card:ℝ)≤2*N := by
    have n1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by exact card_pos.mpr rows)
    have eq : (A.card:ℝ)=(N:ℝ)+1 := by exact_mod_cast ac
    linarith
  have logM : Real.log M≤20*(k:ℝ)*Real.log 2 := by
    have h := Real.log_le_log mp mr
    dsimp [T] at h
    push_cast at h
    rw [Real.log_pow,lp] at h
    linarith
  have logn : 0≤Real.log M := Real.log_nonneg (by exact_mod_cast (show 1≤M by omega))
  have bbig : Real.log M/(20*Real.log 2)≤(B:ℝ)-1 := by
    apply (div_le_iff₀ (by positivity : 0<20*Real.log 2)).mpr
    have kk : (k:ℝ)≤(B:ℝ)-1 := by dsimp [B]; push_cast; exact_mod_cast (show k≤2*k-1 by omega)
    exact logM.trans (by nlinarith only [mul_le_mul_of_nonneg_right kk l2.le])
  have sparsity : (A.card:ℝ)≤ε*M := by
    have dge : (x:ℝ)≤d := by rw [de]; exact_mod_cast (Nat.le_pow (by decide : 0<2) : x≤x^2)
    have ep' := (div_le_iff₀ ep).mp ke
    have ed : 4≤ε*d := by nlinarith only [ep',mul_le_mul_of_nonneg_right (kxr.trans dge) ep.le]
    have em : 4≤ε*M := by nlinarith only [ep',mul_le_mul_of_nonneg_right (kxr.trans mXr) ep.le]
    have div : (M:ℝ)/d≤ε*M/4 := by
      apply (div_le_iff₀ dr).mpr
      nlinarith only [mul_le_mul_of_nonneg_right ed mp.le]
    have eq : (A.card:ℝ)=(N:ℝ)+1 := by exact_mod_cast ac
    linarith only [eq,nup,div,em]
  have final : (1/(160*D*Real.log 2))*(A.card:ℝ)*Real.log M≤obstructionExpectation P T B := by
    calc
      _ ≤ (1/(160*D*Real.log 2))*(2*N)*Real.log M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left an (by positivity)) logn
      _ = (Real.log M/(20*Real.log 2))*(N/(4*D)) := by ring
      _ ≤ ((B:ℝ)-1)*(N/(4*D)) := mul_le_mul_of_nonneg_right bbig (by positivity)
      _ ≤ _ := er
  refine ⟨k,?_⟩
  have e13 : x^13=2^(13*k) := by dsimp [x]; rw [← pow_mul,Nat.mul_comm]
  have e15 : x^15=2^(15*k) := by dsimp [x]; rw [← pow_mul,Nat.mul_comm]
  have e20 : T=2^(20*k) := by dsimp [T,x]; rw [← pow_mul,Nat.mul_comm]
  have ep' : P=primesTo (2^(15*k)) \ primesTo (2^(13*k)) := by simp [P,e13,e15]
  have result : R≤M ∧ A.Nonempty ∧ (∀ a∈A,2≤a ∧ a≤M) ∧
    (A.card:ℝ)≤ε*M ∧ (1/(160*D*Real.log 2))*(A.card:ℝ)*Real.log M≤obstructionExpectation P T B :=
    ⟨kR.trans (kx.trans mX),⟨3,mem_insert_self ..⟩,ab,sparsity,final⟩
  simpa only [A,M,B,ep',e20] using result

end
end Erdos708
