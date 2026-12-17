import Erdos708.ObstructionCompletion

namespace Erdos708
open Finset
noncomputable section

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
        R≤M ∧ R≤A.card ∧ A.Nonempty ∧ (∀ a∈A,2≤a ∧ a≤M) ∧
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
    (max (2:ℝ) (max (R:ℝ) (max (20/(13*Real.log 2*a)) (max (16/a) (max (16*D) (4/ε))))))
  obtain ⟨k2r,hk⟩ := max_le_iff.mp hk
  obtain ⟨kRr,hk⟩ := max_le_iff.mp hk
  obtain ⟨klog,hk⟩ := max_le_iff.mp hk
  obtain ⟨ka,hk⟩ := max_le_iff.mp hk
  obtain ⟨kD,ke⟩ := max_le_iff.mp hk
  have k2 : 2≤k := by exact_mod_cast k2r
  have kR : R≤k := by exact_mod_cast kRr
  have kp : (0:ℝ)<k := by linarith only [k2r]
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
      x^13 * (d * i.2) ≤ i.1 * (d * i.2) := Nat.mul_le_mul_right _ p.le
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
    rw [Real.log_pow,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    rw [Real.log_mul (by norm_num : (15:ℝ)≠0) lx.ne',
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
    field_simp [xr.ne'] <;> ring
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
  have nx : (x:ℝ) ≤ N := by
    have e := (div_le_iff₀ ap).mp ka
    have ax : 16 ≤ a*(x:ℝ) := by
      calc
        _ ≤ (k:ℝ)*a := e
        _ ≤ (x:ℝ)*a := mul_le_mul_of_nonneg_right kxr ap.le
        _ = _ := by ring
    have dx : 2 ≤ δ*(x:ℝ) := by dsimp [δ]; linarith only [ax]
    have x17 : (x:ℝ) ≤ (x:ℝ)^17 := by
      simpa using pow_le_pow_right₀ x1 (by decide : 1≤17)
    calc
      _ ≤ 2*(x:ℝ)^17 := by linarith only [x17,xr]
      _ ≤ (δ*(x:ℝ))*(x:ℝ)^17 := mul_le_mul_of_nonneg_right dx (by positivity)
      _ = δ*(x:ℝ)^18 := by ring
      _ ≤ _ := nlower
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
    have e0 : (T:ℝ)/(2*d)=((T:ℝ)/d)/2 := by ring
    have e : (T:ℝ)/d=(x:ℝ)^18 := by linarith only [scale,e0]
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
    have eq : (N:ℝ)^2/(2*D*N)=N/(2*D) := by field_simp [np.ne',Dp.ne'] <;> ring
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
          _ ≤ (1/(4*D))*(N:ℝ) := q
          _ = _ := by ring)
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
    simpa only [Nat.cast_ofNat,mul_assoc] using h
  have logn : 0≤Real.log M := Real.log_nonneg (by exact_mod_cast (show 1≤M by omega))
  have bbig : Real.log M/(20*Real.log 2)≤(B:ℝ)-1 := by
    apply (div_le_iff₀ (by positivity : 0<20*Real.log 2)).mpr
    have be : (B:ℝ)=2*(k:ℝ) := by dsimp [B]; push_cast; ring
    have kk : (k:ℝ)≤(B:ℝ)-1 := by linarith only [be,k2r]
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
      _ = (Real.log M/(20*Real.log 2))*(N/(4*D)) := by
        field_simp [Dp.ne',l2.ne'] <;> ring
      _ ≤ ((B:ℝ)-1)*(N/(4*D)) := mul_le_mul_of_nonneg_right bbig (by positivity)
      _ ≤ _ := er
  refine ⟨k,?_⟩
  have e13 : x^13=2^(13*k) := by dsimp [x]; rw [← pow_mul,Nat.mul_comm]
  have e15 : x^15=2^(15*k) := by dsimp [x]; rw [← pow_mul,Nat.mul_comm]
  have e20 : T=2^(20*k) := by dsimp [T,x]; rw [← pow_mul,Nat.mul_comm]
  have ep' : P=primesTo (2^(15*k)) \ primesTo (2^(13*k)) := by simp [P,e13,e15]
  have nA : N ≤ A.card := by
    change A.card = N+1 at ac
    rw [ac]
    exact Nat.le_succ N
  have result : R≤M ∧ R≤A.card ∧ A.Nonempty ∧ (∀ a∈A,2≤a ∧ a≤M) ∧
    (A.card:ℝ)≤ε*M ∧ (1/(160*D*Real.log 2))*(A.card:ℝ)*Real.log M≤obstructionExpectation P T B :=
    ⟨kR.trans (kx.trans mX),kR.trans (kx.trans ((show x≤N by exact_mod_cast nx).trans nA)),⟨3,mem_insert_self ..⟩,ab,sparsity,final⟩
  simpa only [A,M,B,ep',e20] using result

end
end Erdos708
