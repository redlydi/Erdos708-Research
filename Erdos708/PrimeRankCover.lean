import Erdos708.FewFactorsDensity
import Erdos708.RareRepeatPlacement
import Erdos708.SignedWindow
import Erdos708.RankWeightedSums

namespace Erdos708
open Finset Filter Real
open scoped Topology
noncomputable section

theorem divisible_label_count_exact_rank (A : Finset ℕ) (M k t : ℕ) (u v : ℕ → ℕ)
    (ht : 1 < t) (ha : ∀ a ∈ A, 0 < a ∧ a ≤ M ∧ a.primeFactorsList.length ≤ k)
    (split : ∀ a ∈ A, a = u a * v a) :
    (A.filter (fun a => t ∣ u a)).card + (A.filter (fun a => t ∣ v a)).card ≤
      2 * fewFactors (k-t.primeFactorsList.length) (M/t) := by
  let S := A.filter (t ∣ ·)
  have size : S.card ≤ fewFactors (k-t.primeFactorsList.length) (M/t) := by
    apply card_le_card_of_injOn (fun a => a/t)
    · intro a h
      obtain ⟨mem, dvd⟩ := mem_filter.mp h
      obtain ⟨pos, bound, factors⟩ := ha a mem
      have qpos := Nat.div_pos (Nat.le_of_dvd pos dvd) (by omega : 0 < t)
      have eq := Nat.div_mul_cancel dvd
      have perm := (Nat.perm_primeFactorsList_mul qpos.ne' (by omega : t ≠ 0)).length_eq
      rw [eq, List.length_append] at perm
      have nonempty : t.primeFactorsList ≠ [] := by
        intro e
        have := (Nat.primeFactorsList_eq_nil t).mp e
        omega
      have lt := List.length_pos_iff.mpr nonempty
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨qpos, Nat.div_le_div_right bound⟩, by omega⟩
    · intro a ha' b hb' eq
      have aa := Nat.div_mul_cancel (mem_filter.mp ha').2
      have bb := Nat.div_mul_cancel (mem_filter.mp hb').2
      change a/t = b/t at eq
      exact aa.symm.trans ((congrArg (· * t) eq).trans bb)
  have first : A.filter (fun a => t ∣ u a) ⊆ S := by
    intro a h
    obtain ⟨mem, dvd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem, split a mem ▸ dvd.trans (dvd_mul_right _ _)⟩
  have second : A.filter (fun a => t ∣ v a) ⊆ S := by
    intro a h
    obtain ⟨mem, dvd⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem, split a mem ▸ dvd.trans (dvd_mul_left _ _)⟩
  have l := (card_le_card first).trans size
  have r := (card_le_card second).trans size
  omega


/-- General divisor majorant for the actual row sum. -/
theorem gcd_row_divisor_majorant {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (label : ι→ℕ) (h : ℕ) (hp : 0<h) :
    (∑ i∈S.filter (fun i=>1<h.gcd (label i)),(h.gcd (label i):ℝ))≤
      ∑ t∈h.divisors.filter (fun t=>1<t),
        (t:ℝ)*((S.filter (fun i=>t∣label i)).card:ℝ) := by
  classical
  let D := h.divisors.filter (fun t=>1<t)
  let R := S.filter (fun i=>1<h.gcd (label i))
  have each (i : ι) (hi : i∈R) :
      (h.gcd (label i):ℝ)≤∑ t∈D,if t∣label i then (t:ℝ) else 0 := by
    have gp := (mem_filter.mp hi).2
    have mem : h.gcd (label i)∈D := mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hp.ne'⟩,gp⟩
    have gdiv := Nat.gcd_dvd_right h (label i)
    have h' := single_le_sum (f:=fun t=>if t∣label i then (t:ℝ) else 0)
      (fun t ht=>by change 0≤(if t∣label i then (t:ℝ) else 0); positivity) mem
    simpa [gdiv] using h'
  calc
    _ ≤ ∑ i∈R,∑ t∈D,if t∣label i then (t:ℝ) else 0 := sum_le_sum each
    _ ≤ ∑ i∈S,∑ t∈D,if t∣label i then (t:ℝ) else 0 := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro i hi _
      exact sum_nonneg (fun t ht=>by positivity)
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      rw [← sum_filter]
      simp [mul_comm]

/-- Counting both positions of each row, including equal labels. -/
theorem composite_occurrence_divisible_count (A : Finset ℕ) (M k t a₀ : ℕ)
    (u v : ℕ→ℕ) (ht : 1<t)
    (bounds : ∀ a∈A,0<a ∧ a≤M ∧ a.primeFactorsList.length≤k)
    (split : ∀ a∈A,a=u a*v a) :
    ((compositeOccurrences A a₀ u v).filter (fun i=>t∣splitLabel u v i)).card≤
      2*fewFactors (k-t.primeFactorsList.length) (M/t) := by
  classical
  let V := (compositeOccurrences A a₀ u v).filter (fun i=>t∣splitLabel u v i)
  let L := V.filter (fun i=>i.2=true)
  let R := V.filter (fun i=>i.2=false)
  have row (i : ℕ×Bool) (hi : i∈V) : i.1∈A :=
    mem_of_mem_erase (mem_product.mp (mem_filter.mp (mem_filter.mp hi).1).1).1
  have left : L.card≤(A.filter (fun a=>t∣u a)).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro i hi
      obtain ⟨hv,b⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨row i hv,by simpa [splitLabel,b] using (mem_filter.mp hv).2⟩
    · intro i hi j hj e
      exact Prod.ext e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have right : R.card≤(A.filter (fun a=>t∣v a)).card := by
    apply card_le_card_of_injOn Prod.fst
    · intro i hi
      obtain ⟨hv,b⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨row i hv,by simpa [splitLabel,b] using (mem_filter.mp hv).2⟩
    · intro i hi j hj e
      exact Prod.ext e ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have un : V=L∪R := by
    ext i
    cases e : i.2 <;> simp [L,R,e]
  have cnt := card_union_le L R
  rw [← un] at cnt
  have h := divisible_label_count_exact_rank A M k t u v ht bounds split
  change V.card≤_
  omega

private theorem rank_label_dvd (A : Finset ℕ) (a₀ : ℕ) (u v : ℕ→ℕ)
    (split : ∀ a∈A,a=u a*v a) (i : ℕ×Bool)
    (hi : i∈compositeOccurrences A a₀ u v) :
    i.1∈A ∧ splitLabel u v i∣i.1 := by
  have a : i.1∈A := mem_of_mem_erase (mem_product.mp (mem_filter.mp hi).1).1
  refine ⟨a,?_⟩
  rw [split i.1 a]
  cases e : i.2
  · exact (by simpa [splitLabel,e] using (dvd_mul_left (v i.1) (u i.1)))
  · exact (by simpa [splitLabel,e] using (dvd_mul_right (u i.1) (v i.1)))

private theorem few_factors_mono_rank (j k M : ℕ) (h : j≤k) :
    fewFactors j M≤fewFactors k M :=
  card_le_card (by
    intro a ha
    obtain ⟨hm,hr⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hm,hr.trans h⟩)

/-- Fixed-rank conflict budget, with a uniform threshold independent of
the source set, label multiplicities, and shift. -/
theorem fixed_rank_gcd_row_budget (k : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ (A : Finset ℕ) (a₀ : ℕ) (u v : ℕ→ℕ),
      (∀ a∈A,2≤a ∧ a≤M ∧ a.primeFactorsList.length≤k) →
      (∀ a∈A,a=u a*v a) →
      (∀ a∈A,∀ h∈[u a,v a],∀ p,p.Prime→p∣h→h^2≤a*p) →
      ∀ i∈compositeOccurrences A a₀ u v,
        (∑ j∈(compositeOccurrences A a₀ u v).filter
          (fun j=>1<(splitLabel u v i).gcd (splitLabel u v j)),
          ((splitLabel u v i).gcd (splitLabel u v j):ℝ))≤(M:ℝ)/64 := by
  let δ : ℝ := 1/(128*(2:ℝ)^k)
  have dp : 0<δ := by dsimp [δ]; positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1 (few_factors_sublinear (k-1) δ dp)
  filter_upwards [eventually_ge_atTop (max 64 (N^3))] with M hm
  intro A a₀ u v bounds split greedy i hi
  let h := splitLabel u v i
  let C := compositeOccurrences A a₀ u v
  let D := h.divisors.filter (fun t=>1<t)
  have mp : 0<M := by have := le_max_left 64 (N^3); omega
  obtain ⟨ai,dv⟩ := rank_label_dvd A a₀ u v split i hi
  have hh : 1<h := (mem_filter.mp hi).2.1
  have hp : 0<h := by omega
  have hmem : h∈[u i.1,v i.1] := by cases e : i.2 <;> simp [h,splitLabel,e]
  have cube := composite_label_cube hh (mem_filter.mp hi).2.2
    (fun p pp hd=>(greedy i.1 ai h hmem p pp hd).trans
      (Nat.mul_le_mul_right p (bounds i.1 ai).2.1))
  have hRank : h.primeFactorsList.length≤k :=
    (Nat.primeFactorsList_sublist_of_dvd dv (by have := (bounds i.1 ai).1; omega)).length_le.trans
      (bounds i.1 ai).2.2
  have dcard : D.card≤2^k :=
    (card_filter_le _ _).trans ((divisor_card_le_rank h hp).trans
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) hRank))
  have term (t : ℕ) (ht : t∈D) :
      (t:ℝ)*((C.filter (fun j=>t∣splitLabel u v j)).card:ℝ)≤2*δ*(M:ℝ) := by
    have td := (Nat.mem_divisors.mp (mem_filter.mp ht).1).1
    have gt := (mem_filter.mp ht).2
    have tp : 0<t := by omega
    have th := Nat.le_of_dvd hp td
    have lower : N≤M/t := by
      apply (Nat.le_div_iff_mul_le tp).mpr
      by_contra! bad
      have strict : M^3 < (N*t)^3 := Nat.pow_lt_pow_left bad (by decide)
      have n3 : N^3≤M := (le_max_right 64 (N^3)).trans hm
      have t3 : t^3≤M^2 := (Nat.pow_le_pow_left th 3).trans cube
      have ub : (N*t)^3≤M^3 := by
        rw [mul_pow]
        exact (Nat.mul_le_mul n3 t3).trans_eq (by ring)
      omega
    have cnt := composite_occurrence_divisible_count A M k t a₀ u v gt
      (fun a ha=>⟨by have := (bounds a ha).1; omega,(bounds a ha).2⟩) split
    have nz : 0<t.primeFactorsList.length := by
      apply List.length_pos_iff.mpr
      intro e
      have := (Nat.primeFactorsList_eq_nil t).mp e
      omega
    have sub := few_factors_mono_rank (k-t.primeFactorsList.length) (k-1) (M/t) (by omega)
    have rc : ((C.filter (fun j=>t∣splitLabel u v j)).card:ℝ)≤
        2*(fewFactors (k-1) (M/t):ℝ) := by
      exact_mod_cast cnt.trans (Nat.mul_le_mul_left 2 sub)
    have r := hN (M/t) lower
    have mul : (t:ℝ)*((M/t:ℕ):ℝ)≤M := by
      exact_mod_cast (Nat.mul_comm t (M/t) ▸ Nat.div_mul_le_self M t)
    calc
      _ ≤ (t:ℝ)*(2*(fewFactors (k-1) (M/t):ℝ)) :=
        mul_le_mul_of_nonneg_left rc (Nat.cast_nonneg _)
      _ ≤ (t:ℝ)*(2*δ*((M/t:ℕ):ℝ)) :=
        by
          simpa only [mul_assoc] using
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left r (show (0:ℝ)≤2 by norm_num)) (Nat.cast_nonneg t))
      _ = 2*δ*((t:ℝ)*((M/t:ℕ):ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left mul (show 0≤2*δ by positivity)
  refine (gcd_row_divisor_majorant C (splitLabel u v) h hp).trans ?_
  calc
    _ ≤ ∑ _t∈D,2*δ*(M:ℝ) := sum_le_sum term
    _ = (D.card:ℝ)*(2*δ*(M:ℝ)) := by simp
    _ ≤ (2:ℝ)^k*(2*δ*(M:ℝ)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast dcard) (by positivity)
    _ = (M:ℝ)/64 := by dsimp [δ]; field_simp <;> ring

/-- Main fixed-rank theorem, bounded-prime-factors §§3–6.
No restriction on overlap or on multiplicities of the prime factors. -/
theorem tau_le_bounded_prime_factors (k : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ (A : Finset ℕ) (s : ℕ), A.Nonempty →
      (∀ a∈A,2≤a ∧ a≤M ∧ a.primeFactorsList.length≤k) →
      tau A (window s M)≤2*A.card-1 := by
  classical
  filter_upwards [eventually_ge_atTop (64:ℕ),fixed_rank_gcd_row_budget k] with M hm row
  intro A s ne bounds
  obtain ⟨a₀,ha₀⟩ := ne
  have existsSplit (a : ℕ) :
      ∃ u v : ℕ, a∈A → a=u*v ∧
        ∀ h∈[u,v],∀ p,p.Prime→p∣h→h^2≤a*p := by
    by_cases ha : a∈A
    · obtain ⟨u,v,_,_,e,g⟩ := prime_factor_split a (bounds a ha).1
      exact ⟨u,v,fun _=>⟨e,g⟩⟩
    · exact ⟨1,1,fun h=>False.elim (ha h)⟩
  choose u v huv using existsSplit
  have split : ∀ a∈A,a=u a*v a := fun a ha=>(huv a ha).1
  have greedy : ∀ a∈A,∀ h∈[u a,v a],∀ p,p.Prime→p∣h→h^2≤a*p :=
    fun a ha=>(huv a ha).2
  exact tau_le_gcd_budget_split A s M a₀ u v ha₀ hm
    (fun a ha=>⟨(bounds a ha).1,(bounds a ha).2.1⟩) split greedy
    (row A a₀ u v bounds split greedy)

/-- A positive-window product bound transports to every signed window,
by reflection for negative windows and the singleton zero otherwise. -/
theorem signedTau_le_of_positive_windows (A : Finset ℕ) (M : ℕ)
    (bounds : ∀ a∈A, 0<a ∧ a≤M) (K : ℕ) (hk : 1≤K)
    (positive : ∀ s : ℕ, tau A (window s M)≤K) (x : ℤ) :
    signedTau A (signedWindow x M)≤K := by
  classical
  have lift (s : ℕ) (f : ℕ → ℤ) (inj : Function.Injective f)
      (abs : ∀ b, (f b).natAbs=b)
      (inside : ∀ b∈window s M, f b∈signedWindow x M) :
      signedTau A (signedWindow x M)≤K := by
    let I := window s M
    have adm : Admissible A I :=
      admissible_of_covers (fun a ha=>(bounds a ha).1.ne')
        (fun b hb=>by have h := (mem_Ioc.mp hb).1; omega)
        (fun a ha=>(bounds a ha).2) (whole_window_covers s bounds)
    have ex : (sizes I (Admissible A)).Nonempty :=
      ⟨I.card,I,Finset.Subset.rfl,adm,rfl⟩
    obtain ⟨B,sub,ba,card⟩ := Nat.sInf_mem ex
    have subset : B.image f ⊆ signedWindow x M := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact inside a (sub ha)
    have sa : signedAdmissible A (B.image f) := by
      let absHom : ℤ →* ℕ :=
        { toFun := Int.natAbs, map_one' := rfl, map_mul' := Int.natAbs_mul }
      have target : (∏ b ∈ B.image f,b).natAbs = ∏ b∈B.image f,b.natAbs :=
        map_prod absHom id (B.image f)
      have src : (∏ a∈A,(a:ℤ)).natAbs = ∏ a∈A,a := by
        rw [show (∏ a∈A,(a:ℤ)) = ((∏ a∈A,a : ℕ):ℤ) by push_cast; rfl,
          Int.natAbs_natCast]
      unfold signedAdmissible
      rw [← Int.natAbs_dvd_natAbs,src,target,Finset.prod_image (fun a _ b _ e=>inj e)]
      simpa only [abs] using ba
    exact (Nat.sInf_le (s := {k : ℕ | ∃ B ⊆ signedWindow x M,
      signedAdmissible A B ∧ B.card=k})
      ⟨B.image f,subset,sa,(card_image_of_injective B inj).trans card⟩).trans (positive s)
  by_cases hz : (0:ℤ)∈signedWindow x M
  · have h : signedTau A (signedWindow x M)≤1 := by
      apply Nat.sInf_le
      exact ⟨{0},singleton_subset_iff.mpr hz,by simp [signedAdmissible],by simp⟩
    exact h.trans hk
  by_cases hx : 0≤x
  · let s := x.toNat
    have sx : (s:ℤ)=x := Int.toNat_of_nonneg hx
    apply lift s (fun b=> (b:ℤ)) (fun a b e=>by exact_mod_cast e)
      Int.natAbs_natCast
    intro b hb
    have h := mem_Ioc.mp hb
    apply mem_Ioc.mpr
    omega
  · have he : x+(M:ℤ)<0 := by
      by_contra! h
      exact hz (mem_Ioc.mpr ⟨by omega,h⟩)
    let s := (-x-(M:ℤ)-1).toNat
    have sx : (s:ℤ)=-x-(M:ℤ)-1 := Int.toNat_of_nonneg (by omega)
    apply lift s (fun b=> -(b:ℤ)) (fun a b e=>by omega)
      (fun b=>by simp)
    intro b hb
    have h := mem_Ioc.mp hb
    apply mem_Ioc.mpr
    omega

/-- The fixed-rank theorem for every interval of M consecutive integers. -/
theorem signedTau_le_bounded_prime_factors (k : ℕ) :
    ∀ᶠ M : ℕ in atTop, ∀ (A : Finset ℕ) (x : ℤ), A.Nonempty →
      (∀ a∈A,2≤a ∧ a≤M ∧ a.primeFactorsList.length≤k) →
      signedTau A (signedWindow x M)≤2*A.card-1 := by
  filter_upwards [tau_le_bounded_prime_factors k] with M h
  intro A x ne bounds
  have n := card_pos.mpr ne
  exact signedTau_le_of_positive_windows A M
    (fun a ha=>⟨by have := (bounds a ha).1; omega,(bounds a ha).2.1⟩)
    (2*A.card-1) (by omega) (fun s=>h A s ne bounds) x

/-- The same bound for all sufficiently large source cardinalities. -/
theorem signedTau_le_bounded_prime_factors_large_card (k : ℕ) :
    ∃ N : ℕ, ∀ (A : Finset ℕ) (M : ℕ) (x : ℤ), A.Nonempty →
      N≤A.card →
      (∀ a∈A,2≤a ∧ a≤M ∧ a.primeFactorsList.length≤k) →
      signedTau A (signedWindow x M)≤2*A.card-1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (signedTau_le_bounded_prime_factors k)
  refine ⟨N,?_⟩
  intro A M x ne large bounds
  have sub : A ⊆ Icc 2 M := fun a ha=>mem_Icc.mpr
    ⟨(bounds a ha).1,(bounds a ha).2.1⟩
  have hc := card_le_card sub
  have cm : (Icc 2 M).card≤M := by simp; omega
  exact hN M (large.trans (hc.trans cm)) A x ne bounds

/-- A uniform finite conflict estimate retaining the full rank subtraction.
The factor four accommodates integer division; it does not change the
logarithmic exponent of the growing-rank theorem. -/
theorem growing_rank_weighted_row (z : ℝ) (zp : 0<z) (zl : z<1)
    (M k : ℕ) (hm : 512≤M) (hl : 4≤log (M:ℝ))
    (A : Finset ℕ) (a₀ : ℕ) (u v : ℕ→ℕ)
    (bounds : ∀ a∈A,2≤a ∧ a≤M ∧ a.primeFactorsList.length≤k)
    (split : ∀ a∈A,a=u a*v a)
    (greedy : ∀ a∈A,∀ h∈[u a,v a],∀ p,p.Prime→p∣h→h^2≤a*p)
    (i : ℕ×Bool) (hi : i∈compositeOccurrences A a₀ u v) :
    (∑ j∈(compositeOccurrences A a₀ u v).filter
      (fun j=>1<(splitLabel u v i).gcd (splitLabel u v j)),
      ((splitLabel u v i).gcd (splitLabel u v j):ℝ))*z^k*log (M:ℝ)≤
      8*(2+2*(log 4/(1-z))*exp (z*(1+log 4/log 2-log (log 2))+2/log 2))*
        (M:ℝ)*(log (M:ℝ))^z*(1+z)^k := by
  classical
  let h := splitLabel u v i
  let C := compositeOccurrences A a₀ u v
  let D := h.divisors.filter (fun t=>1<t)
  let L := log (M:ℝ)
  let K := 2+2*(log 4/(1-z))*exp (z*(1+log 4/log 2-log (log 2))+2/log 2)
  have kp : 0≤K := by dsimp [K]; positivity
  have lp : 0≤L := by dsimp [L]; linarith
  have mp : 0<M := by omega
  obtain ⟨ai,dv⟩ := rank_label_dvd A a₀ u v split i hi
  have hh : 1<h := (mem_filter.mp hi).2.1
  have hp : 0<h := by omega
  have hmem : h∈[u i.1,v i.1] := by cases e : i.2 <;> simp [h,splitLabel,e]
  have cube := composite_label_cube hh (mem_filter.mp hi).2.2
    (fun p pp hd=>(greedy i.1 ai h hmem p pp hd).trans
      (Nat.mul_le_mul_right p (bounds i.1 ai).2.1))
  have hRank : h.primeFactorsList.length≤k :=
    (Nat.primeFactorsList_sublist_of_dvd dv (by have := (bounds i.1 ai).1; omega)).length_le.trans
      (bounds i.1 ai).2.2
  have wp (n : ℕ) : 0≤rankWeight z n := by unfold rankWeight; split <;> positivity
  have term (t : ℕ) (ht : t∈D) :
      (t:ℝ)*((C.filter (fun j=>t∣splitLabel u v j)).card:ℝ)*z^k*L≤
        8*K*(M:ℝ)*L^z*rankWeight z t := by
    have td := (Nat.mem_divisors.mp (mem_filter.mp ht).1).1
    have gt := (mem_filter.mp ht).2
    have tp : 0<t := by omega
    have th := Nat.le_of_dvd hp td
    have t3 : t^3≤M^2 := (Nat.pow_le_pow_left th 3).trans cube
    let q := M/t
    have q8 : 8≤q := by
      apply (Nat.le_div_iff_mul_le tp).mpr
      by_contra! bad
      have strict : M^3 < (8*t)^3 := Nat.pow_lt_pow_left bad (by decide)
      have ub : (8*t)^3≤M^3 := by
        rw [mul_pow]
        exact (Nat.mul_le_mul (show (8:ℕ)^3≤M by omega) t3).trans_eq (by ring)
      omega
    have mlt : M<(q+1)*t := by
      have rem := Nat.mod_lt M tp
      have eq := Nat.mod_add_div M t
      change M<(M/t+1)*t
      rw [Nat.add_mul,one_mul,Nat.mul_comm (M/t) t]
      omega
    have m3 : M<(q+1)^3 := by
      have strict : M^3<((q+1)*t)^3 := Nat.pow_lt_pow_left mlt (by decide)
      rw [mul_pow] at strict
      have ub := Nat.mul_le_mul_left ((q+1)^3) t3
      by_contra! bad
      have lb := Nat.mul_le_mul_right (M^2) bad
      have eq : M*M^2=M^3 := by ring
      omega
    have m4 : M≤q^4 := m3.le.trans (calc
      _ ≤ (2*q)^3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8*q^3 := by ring
      _ ≤ q*q^3 := Nat.mul_le_mul_right _ q8
      _ = _ := by ring)
    have log4q : L≤4*log (q:ℝ) := by
      have hh := Real.log_le_log (show 0<(M:ℝ) by exact_mod_cast mp)
        (show (M:ℝ)≤(q:ℝ)^4 by exact_mod_cast m4)
      rw [Real.log_pow] at hh
      exact hh
    have qlog : 1≤log (q:ℝ) := by dsimp [L] at log4q; linarith
    have logle : log (q:ℝ)≤L := Real.log_le_log
      (show 0<(q:ℝ) by exact_mod_cast (show 0<q by omega))
      (by exact_mod_cast Nat.div_le_self M t)
    have power : (log (q:ℝ))^z≤L^z :=
      Real.rpow_le_rpow (by linarith) logle zp.le
    have tr : t.primeFactorsList.length≤k :=
      (Nat.primeFactorsList_sublist_of_dvd td hp.ne').length_le.trans hRank
    have rankpow : z^k=z^(k-t.primeFactorsList.length)*rankWeight z t := by
      rw [rankWeight,if_neg tp.ne',←pow_add,Nat.sub_add_cancel tr]
    have cnt := composite_occurrence_divisible_count A M k t a₀ u v gt
      (fun a ha=>⟨by have := (bounds a ha).1; omega,(bounds a ha).2⟩) split
    have rc : ((C.filter (fun j=>t∣splitLabel u v j)).card:ℝ)≤
        2*(fewFactors (k-t.primeFactorsList.length) q:ℝ) := by exact_mod_cast cnt
    have tail := rank_few_factors_log_bound z zp zl
      (k-t.primeFactorsList.length) q (by omega) qlog
    change (fewFactors (k-t.primeFactorsList.length) q:ℝ)*
      z^(k-t.primeFactorsList.length)*log (q:ℝ)≤K*(q:ℝ)*(log (q:ℝ))^z at tail
    have tq : (t:ℝ)*(q:ℝ)≤M := by
      exact_mod_cast (Nat.mul_comm t (M/t) ▸ Nat.div_mul_le_self M t)
    calc
      _ ≤ (t:ℝ)*(2*(fewFactors (k-t.primeFactorsList.length) q:ℝ))*z^k*L := by
        gcongr
      _ = 2*(t:ℝ)*((fewFactors (k-t.primeFactorsList.length) q:ℝ)*
        z^(k-t.primeFactorsList.length))*L*rankWeight z t := by rw [rankpow]; ring
      _ ≤ 2*(t:ℝ)*((fewFactors (k-t.primeFactorsList.length) q:ℝ)*
        z^(k-t.primeFactorsList.length))*(4*log (q:ℝ))*rankWeight z t := by
        gcongr
      _ = 8*(t:ℝ)*((fewFactors (k-t.primeFactorsList.length) q:ℝ)*
        z^(k-t.primeFactorsList.length)*log (q:ℝ))*rankWeight z t := by ring
      _ ≤ 8*(t:ℝ)*(K*(q:ℝ)*(log (q:ℝ))^z)*rankWeight z t := by gcongr
      _ = 8*K*((t:ℝ)*(q:ℝ))*(log (q:ℝ))^z*rankWeight z t := by ring
      _ ≤ _ := by gcongr
  have major := gcd_row_divisor_majorant C (splitLabel u v) h hp
  have divisor : (∑ t∈D,rankWeight z t)≤(1+z)^k := calc
    _ ≤ ∑ t∈h.divisors,rankWeight z t :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun t _ _=>wp t)
    _ ≤ (1+z)^h.primeFactorsList.length := rank_weighted_divisor_bound z zp.le h hp
    _ ≤ _ := pow_le_pow_right₀ (by linarith) hRank
  change (∑ j∈C.filter (fun j=>1<h.gcd (splitLabel u v j)),
      (h.gcd (splitLabel u v j):ℝ))*z^k*L≤8*K*(M:ℝ)*L^z*(1+z)^k
  calc
    _ ≤ (∑ t∈D,(t:ℝ)*((C.filter (fun j=>t∣splitLabel u v j)).card:ℝ))*z^k*L := by
      gcongr
    _ = ∑ t∈D,(t:ℝ)*((C.filter (fun j=>t∣splitLabel u v j)).card:ℝ)*z^k*L := by
      rw [sum_mul,sum_mul]
    _ ≤ ∑ t∈D,8*K*(M:ℝ)*L^z*rankWeight z t := sum_le_sum term
    _ = 8*K*(M:ℝ)*L^z*(∑ t∈D,rankWeight z t) := by rw [mul_sum]
    _ ≤ _ := by gcongr

end
end Erdos708
