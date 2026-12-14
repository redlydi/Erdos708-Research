import Erdos708.GroupCompositeRepair
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring

namespace Erdos708
open Finset

private theorem group_repair_list_nonzero (R : List ℕ)
    (pos : ∀ r ∈ R, 0 < r) : R.prod ≠ 0 := by
  induction R with
  | nil => simp
  | cons r R ih =>
    rw [List.prod_cons]
    exact mul_ne_zero (pos r (by simp)).ne'
      (ih (fun c hc => pos c (by simp [hc])))

-- If no unused point is divisible by p, all available p-valuation is
-- already in F. Other prime valuations are unaffected by removing p.
private theorem paired_block_product (M k d : ℕ) (R : List ℕ)
    (pos : ∀ q∈R,0<q)
    (pair : ∀ (X : List ℕ) (x y : ℕ) (Y : List ℕ),
      R=X++x::y::Y → M<k*(x*y))
    (dp : 0<d) (long : 2*d≤R.length) :
    M^d<k^d*R.prod := by
  induction d generalizing R with
  | zero => omega
  | succ d ih =>
    cases R with
    | nil => simp at long <;> omega
    | cons x R =>
      cases R with
      | nil => simp at long <;> omega
      | cons y S =>
        have first := pair [] x y S (by simp)
        have sp : ∀ q∈S,0<q := fun q h=>pos q (by simp [h])
        have tp : ∀ (X : List ℕ) (u v : ℕ) (Y : List ℕ),
            S=X++u::v::Y → M<k*(u*v) := by
          intro X u v Y eq
          exact pair (x::y::X) u v Y (by simp [eq])
        have len : 2*d≤S.length := by
          simp only [List.length_cons] at long
          omega
        by_cases dz : d=0
        · subst d
          simp only [Nat.zero_add,pow_one,List.prod_cons]
          have pp : 0<S.prod := Nat.pos_of_ne_zero (group_repair_list_nonzero S sp)
          calc
            _ < k*(x*y) := first
            _ ≤ k*(x*y*S.prod) :=
              Nat.mul_le_mul_left k (Nat.le_mul_of_pos_right _ pp)
            _ = _ := by ac_rfl
        · have rest := ih S sp tp (by omega) len
          calc
            M^(d+1)=M^d*M := by rw [pow_succ]
            _ < (k^d*S.prod)*(k*(x*y)) := Nat.mul_lt_mul_of_lt_of_lt rest first
            _ = _ := by simp only [pow_succ,List.prod_cons]; ac_rfl

/-- Minimal admissible factor blocks give the exact 2D-1 bound of §5.
The integral power condition is equivalent to (M/k)^D ≥ M
when k and M are positive. -/
theorem exceptional_rank_block_list (a M k D : ℕ) (ap : 0<a) (am : a≤M)
    (dp : 0<D) (power : M*k^D≤M^D) :
    ∃ R : List ℕ, R.prod=a ∧ R.length≤2*D-1 ∧
      ∀ q∈R,0<q ∧ (q.Prime ∨ k*q≤M) := by
  classical
  let good := fun q : ℕ=>0<q ∧ (q.Prime ∨ k*q≤M)
  let P := fun n : ℕ=>∃ R : List ℕ,R.prod=a ∧ (∀ q∈R,good q) ∧ R.length=n
  have ex : ∃ n,P n := by
    refine ⟨_,a.primeFactorsList,Nat.prod_primeFactorsList ap.ne',?_,rfl⟩
    intro q hq
    have pr := Nat.prime_of_mem_primeFactorsList hq
    exact ⟨pr.pos,Or.inl pr⟩
  obtain ⟨R,prodR,hR,len⟩ := Nat.find_spec ex
  have minimal (S : List ℕ) (eq : S.prod=a) (hs : ∀ q∈S,good q) :
      R.length≤S.length := len.le.trans (Nat.find_min' ex ⟨S,eq,hs,rfl⟩)
  have pair : ∀ (X : List ℕ) (x y : ℕ) (Y : List ℕ),
      R=X++x::y::Y → M<k*(x*y) := by
    intro X x y Y eq
    by_contra! h
    have hx : x∈R := by rw [eq]; simp
    have hy : y∈R := by rw [eq]; simp
    have prodS : (X++(x*y)::Y).prod=a := by
      rw [←prodR,eq]
      simp only [List.prod_append,List.prod_cons]
      ac_rfl
    have goodS : ∀ q∈X++(x*y)::Y,good q := by
      intro q hq
      rcases List.mem_append.mp hq with hX | hrest
      · exact hR q (by rw [eq]; simp [hX])
      · rcases List.mem_cons.mp hrest with e | hY
        · subst q
          exact ⟨Nat.mul_pos (hR x hx).1 (hR y hy).1,Or.inr h⟩
        · exact hR q (by rw [eq]; simp [hY])
    have shorter := minimal (X++(x*y)::Y) prodS goodS
    rw [eq] at shorter
    simp only [List.length_append,List.length_cons] at shorter
    omega
  refine ⟨R,prodR,?_,hR⟩
  by_contra! long
  have h := paired_block_product M k D R (fun q hq=>(hR q hq).1)
    pair dp (by omega)
  rw [prodR] at h
  have ub : k^D*a≤M^D :=
    (Nat.mul_le_mul_left (k^D) am).trans (by simpa only [Nat.mul_comm] using power)
  omega

theorem exceptional_rank_block_family (A : Finset ℕ) (M k D : ℕ)
    (bounds : ∀ a∈A,0<a ∧ a≤M) (dp : 0<D) (power : M*k^D≤M^D) :
    ∃ R : List ℕ, R.prod=A.prod id ∧ R.length≤(2*D-1)*A.card ∧
      ∀ q∈R,0<q ∧ (q.Prime ∨ k*q≤M) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp,by simp⟩
  | @insert a A ha ih =>
    obtain ⟨ap,am⟩ := bounds a (mem_insert_self ..)
    obtain ⟨R,e,l,g⟩ := exceptional_rank_block_list a M k D ap am dp power
    obtain ⟨S,f,m,h⟩ := ih (fun b hb=>bounds b (mem_insert_of_mem hb))
    refine ⟨R++S,by rw [List.prod_append,e,f,prod_insert ha]; rfl,?_,?_⟩
    · rw [List.length_append,card_insert_of_not_mem ha,Nat.mul_add,Nat.mul_one]
      omega
    · intro q hq
      exact (List.mem_append.mp hq).elim (g q) (h q)

/-- The exact exceptional-row repair inequality, without using
any rank hypothesis on the discarded rows. -/
theorem tau_le_exceptional_rank_repair (A G : Finset ℕ) (M s D : ℕ)
    (sub : G⊆A) (bounds : ∀ a∈A,0<a ∧ a≤M)
    (good : tau G (window s M)≤2*G.card-1)
    (dp : 0<D) (power : M*(3*A.card)^D≤M^D)
    (room : 2*G.card-1+(2*D-1)*(A\G).card≤3*A.card) :
    tau A (window s M)≤2*G.card-1+(2*D-1)*(A\G).card := by
  classical
  let I := window s M
  let k := 2*G.card-1+(2*D-1)*(A\G).card
  have pos : ∀ b∈I,b≠0 :=
    fun b hb=>(Nat.zero_lt_of_lt (mem_Ioc.mp hb).1).ne'
  have ap : ∀ a∈A,a≠0 := fun a ha=>(bounds a ha).1.ne'
  have whole := admissible_of_covers ap pos (fun a ha=>(bounds a ha).2)
    (whole_window_covers s bounds)
  have gBounds : ∀ a∈G,0<a ∧ a≤M := fun a ha=>bounds a (sub ha)
  have gWhole : Admissible G I :=
    admissible_of_covers (fun a ha=>(gBounds a ha).1.ne') pos
      (fun a ha=>(gBounds a ha).2) (whole_window_covers s gBounds)
  have ex : (sizes I (Admissible G)).Nonempty :=
    ⟨I.card,I,Finset.Subset.rfl,gWhole,rfl⟩
  obtain ⟨F,fs,fa,fc⟩ := Nat.sInf_mem ex
  obtain ⟨R,rp,rl,rg⟩ := exceptional_rank_block_family (A\G) M (3*A.card) D
    (fun a ha=>bounds a (mem_sdiff.mp ha).1) dp power
  have source : A.prod id=G.prod id*(A\G).prod id := by
    rw [Nat.mul_comm,Finset.prod_sdiff sub]
  have cover : A.prod id∣F.prod id*R.prod := by
    rw [source,rp]
    exact mul_dvd_mul fa dvd_rfl
  have space : F.card+R.length≤k := by
    have fc' : F.card≤2*G.card-1 := fc.le.trans good
    dsimp [k]
    omega
  have eligible : ∀ q∈R,0<q ∧ (q=1 ∨ q.Prime ∨ k≤countLevel I q) := by
    intro q hq
    obtain ⟨qp,hq⟩ := rg q hq
    refine ⟨qp,Or.inr ?_⟩
    exact hq.imp_right (fun h=>room.trans (interval_multiple_capacity s M q (3*A.card) qp h))
  obtain ⟨B,bi,_,bc,bd⟩ := group_repair_budget I (A.prod id) k
    pos (prod_ne_zero_iff.mpr ap) whole R F fs space cover eligible
  exact (Nat.sInf_le (s:=sizes I (Admissible A)) ⟨B,bi,bd,rfl⟩).trans bc

/-- The original logarithmic ceiling supplies the exact integer
power certificate needed by the exceptional-row theorem. -/
noncomputable def exceptionalRankD (M K : ℕ) : ℕ :=
  Nat.ceil (Real.log (M:ℝ)/Real.log ((M:ℝ)/(K:ℝ)))

theorem exceptional_rank_ceiling_power (M K : ℕ) (kp : 0<K) (large : K<M) :
    0<exceptionalRankD M K ∧ M*K^(exceptionalRankD M K)≤M^(exceptionalRankD M K) := by
  let D := exceptionalRankD M K
  let U := (M:ℝ)/(K:ℝ)
  have kr : 0<(K:ℝ) := by exact_mod_cast kp
  have mr : 1<(M:ℝ) := by exact_mod_cast (show 1<M by omega)
  have mp : 0<(M:ℝ) := by linarith
  have u1 : 1<U := (lt_div_iff₀ kr).mpr (by simpa using (show (K:ℝ)<(M:ℝ) by exact_mod_cast large))
  have up : 0<U := by linarith
  have lp : 0<Real.log U := Real.log_pos u1
  have rp : 0<Real.log (M:ℝ)/Real.log U := div_pos (Real.log_pos mr) lp
  have ceil : Real.log (M:ℝ)/Real.log U≤(D:ℝ) := Nat.le_ceil _
  have dp : 0<D := by
    by_contra! h
    have z : D=0 := by omega
    rw [z,Nat.cast_zero] at ceil
    linarith
  have power : (M:ℝ)≤U^D := by
    apply (Real.log_le_log_iff mp (pow_pos up D)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ lp).mp ceil
  have mul : (M:ℝ)*(K:ℝ)^D≤(M:ℝ)^D := by
    dsimp [U] at power
    rw [div_pow] at power
    exact (le_div_iff₀ (pow_pos kr D)).mp power
  exact ⟨dp,by exact_mod_cast mul⟩

/-- Exceptional-row theorem with D defined by the report's logarithmic
ceiling rather than an assumed block-count bound. -/
theorem tau_le_exceptional_rank_ceiling (A G : Finset ℕ) (M s : ℕ)
    (sub : G⊆A) (gne : G.Nonempty) (bounds : ∀ a∈A,0<a ∧ a≤M)
    (good : tau G (window s M)≤2*G.card-1) (large : 3*A.card<M)
    (room : 2*G.card-1+(2*exceptionalRankD M (3*A.card)-1)*(A\G).card≤3*A.card) :
    tau A (window s M)≤2*G.card-1+(2*exceptionalRankD M (3*A.card)-1)*(A\G).card := by
  have gn := card_pos.mpr gne
  have ga := card_le_card sub
  obtain ⟨dp,power⟩ := exceptional_rank_ceiling_power M (3*A.card) (by omega) large
  exact tau_le_exceptional_rank_repair A G M s (exceptionalRankD M (3*A.card))
    sub bounds good dp power room

end Erdos708
