import Erdos708.Placement
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat

namespace Erdos708
open Finset

/-- The first label is the accumulator; each subsequent label contributes
one composite correction, with repetitions retained. -/
def groupRepairLcm (L : ℕ) : List ℕ → ℕ
  | [] => L
  | h :: hs => groupRepairLcm (Nat.lcm h L) hs

def groupRepairFactors (L : ℕ) : List ℕ → List ℕ
  | [] => []
  | h :: hs => Nat.gcd h L :: groupRepairFactors (Nat.lcm h L) hs

/-- Equation (5.1) of the group-deficit report, in accumulator form. -/
theorem group_repair_identity (L : ℕ) (hs : List ℕ) :
    L * hs.prod = groupRepairLcm L hs * (groupRepairFactors L hs).prod := by
  induction hs generalizing L with
  | nil => simp [groupRepairLcm, groupRepairFactors]
  | cons h hs ih =>
    simp only [List.prod_cons, groupRepairLcm, groupRepairFactors]
    have step : L*h = Nat.lcm h L * Nat.gcd h L := by
      calc
        L*h = h*L := Nat.mul_comm _ _
        _ = Nat.gcd h L * Nat.lcm h L := (Nat.gcd_mul_lcm h L).symm
        _ = _ := Nat.mul_comm _ _
    calc
      L*(h*hs.prod) = (Nat.lcm h L * Nat.gcd h L)*hs.prod := by
        rw [← Nat.mul_assoc, step]
      _ = Nat.gcd h L * (Nat.lcm h L * hs.prod) := by ac_rfl
      _ = _ := by rw [ih (Nat.lcm h L)]; ac_rfl

private theorem group_repair_length (L : ℕ) (hs : List ℕ) :
    (groupRepairFactors L hs).length = hs.length := by
  induction hs generalizing L with
  | nil => rfl
  | cons h hs ih => simp [groupRepairFactors, ih]

private theorem group_repair_lcm_dvd (L b : ℕ) (hs : List ℕ)
    (hL : L ∣ b) (hhs : ∀ h ∈ hs, h ∣ b) :
    groupRepairLcm L hs ∣ b := by
  induction hs generalizing L with
  | nil => exact hL
  | cons h hs ih =>
    exact ih (Nat.lcm h L)
      (Nat.lcm_dvd (hhs h (by simp)) hL)
      (fun c hc => hhs c (by simp [hc]))

private theorem group_repair_assemble (F : Finset ℕ) (head : ℕ → ℕ)
    (tail : ℕ → List ℕ) (hhead : ∀ b ∈ F, head b ∣ b)
    (htail : ∀ b ∈ F, ∀ c ∈ tail b, c ∣ b) :
    ∃ R : List ℕ,
      R.length = ∑ b ∈ F, (tail b).length ∧
      (∀ c ∈ R, ∃ b ∈ F, c ∈ groupRepairFactors (head b) (tail b)) ∧
      (∏ b ∈ F, head b * (tail b).prod) ∣ F.prod id * R.prod := by
  induction F using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | @insert b F hb ih =>
    obtain ⟨R, len, mem, old⟩ := ih
      (fun i hi => hhead i (mem_insert_of_mem hi))
      (fun i hi c hc => htail i (mem_insert_of_mem hi) c hc)
    let C := groupRepairFactors (head b) (tail b)
    have localDiv : head b * (tail b).prod ∣ b*C.prod := by
      rw [group_repair_identity]
      exact mul_dvd_mul (group_repair_lcm_dvd (head b) b (tail b)
        (hhead b (mem_insert_self ..)) (htail b (mem_insert_self ..))) dvd_rfl
    refine ⟨C ++ R, ?_, ?_, ?_⟩
    · simp only [C, List.length_append, group_repair_length, len, sum_insert hb]
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact ⟨b, mem_insert_self .., hc⟩
      · obtain ⟨i, hi, hci⟩ := mem c hc
        exact ⟨i, mem_insert_of_mem hi, hci⟩
    · simp only [prod_insert hb, List.prod_append]
      convert (mul_dvd_mul localDiv old) using 1 <;> ac_rfl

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
private theorem group_repair_skip_prime (I F : Finset ℕ) (D p t : ℕ)
    (pos : ∀ b ∈ I, b ≠ 0) (dpos : D ≠ 0) (tpos : t ≠ 0)
    (sub : F ⊆ I) (hp : p.Prime)
    (whole : D ∣ I.prod id) (given : D ∣ F.prod id * (p*t))
    (none : ¬ ∃ b ∈ I, b ∉ F ∧ p ∣ b) :
    D ∣ F.prod id * t := by
  have i0 : I.prod id ≠ 0 := prod_ne_zero_iff.mpr pos
  have f0 : F.prod id ≠ 0 := prod_ne_zero_iff.mpr (fun b hb => pos b (sub hb))
  have q0 : (I \ F).prod id ≠ 0 := prod_ne_zero_iff.mpr
    (fun b hb => pos b (mem_sdiff.mp hb).1)
  have outside : ((I \ F).prod id).factorization p = 0 := by
    have qpos : ∀ b ∈ I \ F, b ≠ 0 := fun b hb => pos b (mem_sdiff.mp hb).1
    change (∏ b ∈ I \ F, b).factorization p = 0
    rw [Nat.factorization_prod qpos, Finsupp.finset_sum_apply]
    apply sum_eq_zero
    intro b hb
    exact Classical.byContradiction (fun h => none ⟨b, (mem_sdiff.mp hb).1,
      (mem_sdiff.mp hb).2, Nat.dvd_of_factorization_pos h⟩)
  have split : I.prod id = F.prod id * (I \ F).prod id := by
    calc
      I.prod id = (F ∪ (I \ F)).prod id :=
        congrArg (fun S : Finset ℕ => S.prod id) (union_sdiff_of_subset sub).symm
      _ = _ := prod_union disjoint_sdiff
  have allp := (Nat.factorization_le_iff_dvd dpos i0).mpr whole p
  rw [split, Nat.factorization_mul f0 q0, Finsupp.add_apply, outside, add_zero] at allp
  apply (Nat.factorization_le_iff_dvd dpos (mul_ne_zero f0 tpos)).mp
  intro q
  rw [Nat.factorization_mul f0 tpos, Finsupp.add_apply]
  by_cases same : q = p
  · subst q
    omega
  · have h := (Nat.factorization_le_iff_dvd dpos
        (mul_ne_zero f0 (mul_ne_zero hp.ne_zero tpos))).mpr given q
    have z : p.factorization q = 0 := by
      exact Classical.byContradiction (fun nz => same (hp.eq_of_factorization_pos nz).symm)
    rw [Nat.factorization_mul f0 (mul_ne_zero hp.ne_zero tpos),
      Nat.factorization_mul hp.ne_zero tpos, Finsupp.add_apply,
      Finsupp.add_apply, z, zero_add] at h
    exact h

private theorem group_repair_budget (I : Finset ℕ) (D k : ℕ)
    (pos : ∀ b ∈ I, b ≠ 0) (dpos : D ≠ 0) (whole : D ∣ I.prod id)
    (R : List ℕ) (F : Finset ℕ) (sub : F ⊆ I)
    (room : F.card + R.length ≤ k) (covering : D ∣ F.prod id * R.prod)
    (eligible : ∀ r ∈ R, 0 < r ∧ (r = 1 ∨ r.Prime ∨ k ≤ countLevel I r)) :
    ∃ B ⊆ I, F ⊆ B ∧ B.card ≤ k ∧ D ∣ B.prod id := by
  induction R generalizing F with
  | nil => exact ⟨F, sub, Subset.rfl, by simpa using room, by simpa using covering⟩
  | cons r R ih =>
    have er : ∀ c ∈ R, 0 < c ∧ (c = 1 ∨ c.Prime ∨ k ≤ countLevel I c) :=
      fun c hc => eligible c (by simp [hc])
    have budget : F.card + R.length + 1 ≤ k := by simpa [Nat.add_assoc] using room
    simp only [List.prod_cons] at covering
    by_cases fresh : ∃ b ∈ I, b ∉ F ∧ r ∣ b
    · obtain ⟨b, bi, bf, div⟩ := fresh
      have step : D ∣ (insert b F).prod id * R.prod := by
        rw [prod_insert bf]
        change D ∣ (b * F.prod id) * R.prod
        apply covering.trans
        obtain ⟨z, hz⟩ := div
        refine ⟨z, ?_⟩
        rw [hz]
        ac_rfl
      have newroom : (insert b F).card + R.length ≤ k := by
        rw [card_insert_of_not_mem bf]
        omega
      obtain ⟨B, bI, fB, bc, bd⟩ := ih (insert b F) (insert_subset bi sub)
        newroom step er
      exact ⟨B, bI, (subset_insert b F).trans fB, bc, bd⟩
    · have step : D ∣ F.prod id * R.prod := by
        rcases (eligible r (by simp)).2 with one | prime | many
        · simpa [one] using covering
        · exact group_repair_skip_prime I F D r R.prod pos dpos
            (group_repair_list_nonzero R (fun c hc => (er c hc).1))
            sub prime whole covering fresh
        · exfalso
          have inc : I.filter (r ∣ ·) ⊆ F := by
            intro b hb
            by_contra nb
            exact fresh ⟨b, (mem_filter.mp hb).1, nb, (mem_filter.mp hb).2⟩
          have card : countLevel I r ≤ F.card := card_le_card inc
          omega
      exact ih F sub (by omega) step er

/-- Proposition 5.2: a grouped assignment with one initial label at each
occupied point (including the reserved full modulus), followed by its
other labels, and postponed primes. The product and slot conditions are
the original partition of the source and its counted slot budget.
Every composite correction is small enough to find a fresh multiple. -/
theorem tau_le_group_composite_repair (A F : Finset ℕ) (s M : ℕ)
    (head : ℕ → ℕ) (tail : ℕ → List ℕ) (P : List ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) (sub : F ⊆ window s M)
    (hhead : ∀ b ∈ F, head b ∣ b)
    (htail : ∀ b ∈ F, ∀ c ∈ tail b, c ∣ b)
    (source : A.prod id ∣ (∏ b ∈ F, head b * (tail b).prod) * P.prod)
    (budget : F.card + (∑ b ∈ F, (tail b).length) + P.length ≤ 2*A.card-1)
    (primeP : ∀ p ∈ P, p.Prime)
    (small : ∀ b ∈ F, ∀ c ∈ groupRepairFactors (head b) (tail b),
      0 < c ∧ (c = 1 ∨ c.Prime ∨ (2*A.card-1)*c ≤ M)) :
    tau A (window s M) ≤ 2*A.card-1 := by
  let I := window s M
  let k := 2*A.card-1
  have pos : ∀ b ∈ I, b ≠ 0 := by
    intro b hb
    exact (Nat.zero_lt_of_lt (mem_Ioc.mp hb).1).ne'
  have apos : ∀ a ∈ A, a ≠ 0 := fun a ha => (bounds a ha).1.ne'
  have whole : A.prod id ∣ I.prod id :=
    admissible_of_covers apos pos (fun a ha => (bounds a ha).2)
      (whole_window_covers s bounds)
  obtain ⟨R, len, mem, grouped⟩ := group_repair_assemble F head tail hhead htail
  have cov : A.prod id ∣ F.prod id * (R ++ P).prod := by
    apply source.trans
    rw [List.prod_append]
    have h := mul_dvd_mul grouped (dvd_rfl : P.prod ∣ P.prod)
    simpa only [Nat.mul_assoc] using h
  have room : F.card + (R ++ P).length ≤ k := by
    rw [List.length_append, len]
    simpa [k, Nat.add_assoc] using budget
  have eligible : ∀ c ∈ R ++ P, 0 < c ∧ (c = 1 ∨ c.Prime ∨ k ≤ countLevel I c) := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨b, hb, hm⟩ := mem c hc
      obtain ⟨cp, h⟩ := small b hb c hm
      refine ⟨cp, ?_⟩
      rcases h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (interval_multiple_capacity s M c k cp h))
    · exact ⟨(primeP c hc).pos, Or.inr (Or.inl (primeP c hc))⟩
  obtain ⟨B, bi, _, bc, bd⟩ := group_repair_budget I (A.prod id) k pos
    (prod_ne_zero_iff.mpr apos) whole (R ++ P) F sub room cov eligible
  exact (Nat.sInf_le (s := sizes I (Admissible A)) ⟨B, bi, bd, rfl⟩).trans bc

/-- Pairwise coprime demands at one point can be paid by that single
point, even when the demands are indexed by separate source occurrences. -/
private theorem coprime_fibre_product_dvd {ι : Type*} (S : Finset ι)
    (label : ι → ℕ) (b : ℕ)
    (dvd : ∀ i ∈ S, label i ∣ b)
    (cp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (label i).Coprime (label j)) :
    (∏ i ∈ S, label i) ∣ b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have rest := ih (fun j hj => dvd j (mem_insert_of_mem hj))
      (fun j hj k hk ne => cp j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) ne)
    have c : (label i).Coprime (∏ j ∈ S, label j) :=
      Nat.coprime_prod_right_iff.mpr (fun j hj =>
        cp i (mem_insert_self ..) j (mem_insert_of_mem hj)
          (fun eq => hi (eq.symm ▸ hj)))
    rw [prod_insert hi, ← c.lcm_eq_mul]
    exact Nat.lcm_dvd (dvd i (mem_insert_self ..)) rest

/-- Section 4: actual product covering from a conflict-free assignment,
a reserved full modulus and the postponed simple-prime demands. -/
theorem tau_le_coprime_assignment {ι : Type*} (A : Finset ℕ) (s M b₀ a₀ : ℕ)
    (S : Finset ι) (label point : ι → ℕ) (P : List ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (reserve : b₀ ∈ window s M) (rdvd : a₀ ∣ b₀)
    (place : ∀ i ∈ S, point i ∈ window s M ∧ point i ≠ b₀ ∧ label i ∣ point i)
    (cp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → point i = point j → (label i).Coprime (label j))
    (source : A.prod id ∣ (a₀ * (∏ i ∈ S, label i)) * P.prod)
    (budget : 1 + S.card + P.length ≤ 2*A.card-1)
    (primeP : ∀ p ∈ P, p.Prime) :
    tau A (window s M) ≤ 2*A.card-1 := by
  classical
  let I := window s M
  let K := S.image point
  let F := insert b₀ K
  have fresh : b₀ ∉ K := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_image.mp h
    exact (place i hi).2.1 eq
  have sub : F ⊆ I := by
    apply insert_subset reserve
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact (place i hi).1
  have grouped : (∏ i ∈ S, label i) ∣ K.prod id := by
    rw [← prod_fiberwise_of_maps_to (s:=S) (t:=K) (g:=point)
      (fun i hi => mem_image_of_mem point hi) label]
    apply prod_dvd_prod_of_dvd
    intro b hb
    apply coprime_fibre_product_dvd
    · intro i hi
      obtain ⟨hs,eq⟩ := mem_filter.mp hi
      exact eq ▸ (place i hs).2.2
    · intro i hi j hj ne
      obtain ⟨hiS,hiB⟩ := mem_filter.mp hi
      obtain ⟨hjS,hjB⟩ := mem_filter.mp hj
      exact cp i hiS j hjS ne (hiB.trans hjB.symm)
  have cov : A.prod id ∣ F.prod id * P.prod := by
    apply source.trans
    rw [show F.prod id = b₀ * K.prod id by exact prod_insert fresh]
    exact mul_dvd_mul (mul_dvd_mul rdvd grouped) dvd_rfl
  have room : F.card + P.length ≤ 2*A.card-1 := by
    have h : K.card ≤ S.card := card_image_le
    have eq : F.card = K.card+1 := card_insert_of_not_mem fresh
    omega
  have pos : ∀ b ∈ I, b ≠ 0 := by
    intro b hb
    exact (Nat.zero_lt_of_lt (mem_Ioc.mp hb).1).ne'
  have apos : ∀ a ∈ A, a ≠ 0 := fun a ha => (bounds a ha).1.ne'
  have whole : A.prod id ∣ I.prod id :=
    admissible_of_covers apos pos (fun a ha => (bounds a ha).2)
      (whole_window_covers s bounds)
  obtain ⟨B,bi,_,bc,bd⟩ := group_repair_budget I (A.prod id) (2*A.card-1) pos
    (prod_ne_zero_iff.mpr apos) whole P F sub room cov
    (fun p hp => ⟨(primeP p hp).pos, Or.inr (Or.inl (primeP p hp))⟩)
  exact (Nat.sInf_le (s := sizes I (Admissible A)) ⟨B,bi,bd,rfl⟩).trans bc

private theorem group_lcm_factorization {ι : Type*} (S : Finset ι) (h : ι→ℕ)
    (p : ℕ) (pos : ∀ i∈S,h i≠0) :
    (S.lcm h).factorization p = S.sup (fun i=>(h i).factorization p) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S fresh ih =>
    have rest : ∀ j∈S,h j≠0 := fun j hj=>pos j (mem_insert_of_mem hj)
    have nz : S.lcm h ≠ 0 := by
      intro z
      obtain ⟨j,hj,e⟩ := (Set.mem_image h (↑S : Set ι) 0).mp ((Finset.lcm_eq_zero_iff).mp z)
      exact rest j hj e
    rw [lcm_insert,sup_insert]
    change (Nat.lcm (h i) (S.lcm h)).factorization p = _
    rw [Nat.factorization_lcm (pos i (mem_insert_self ..)) nz,Finsupp.sup_apply,ih rest]

/-- Equation (2.1) for actual positive integer labels, prime by prime.
The right side counts all copies of each prime-power level except one;
the left side is the exact valuation lost when the product is replaced
by the least common multiple. -/
theorem group_prime_level_deficit {ι : Type*} (S : Finset ι) (h : ι→ℕ)
    (p K : ℕ) (hp : p.Prime) (pos : ∀ i∈S,h i≠0)
    (bound : ∀ i∈S,(h i).factorization p≤K) :
    ((∏ i∈S,h i).factorization p:ℝ) - ((S.lcm h).factorization p:ℝ) =
      ∑ j∈Icc 1 K,max (((S.filter (fun i=>p^j∣h i)).card:ℝ)-1) 0 := by
  classical
  let v := S.sup (fun i=>(h i).factorization p)
  let m := fun j : ℕ => (S.filter (fun i=>p^j∣h i)).card
  have vmax : v≤K := Finset.sup_le bound
  have levels : (Icc 1 K).filter (fun j=>0<m j)=Icc 1 v := by
    ext j
    constructor
    · intro hj
      obtain ⟨jk,jn⟩ := mem_filter.mp hj
      obtain ⟨i,hi⟩ := card_pos.mp jn
      obtain ⟨is,div⟩ := mem_filter.mp hi
      have le := (hp.pow_dvd_iff_le_factorization (pos i is)).mp div
      exact mem_Icc.mpr ⟨(mem_Icc.mp jk).1,le.trans (Finset.le_sup (f:=fun i=>(h i).factorization p) is)⟩
    · intro hj
      obtain ⟨j1,jv⟩ := mem_Icc.mp hj
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨j1,jv.trans vmax⟩,?_⟩
      apply card_pos.mpr
      apply Classical.byContradiction
      intro noMem
      have up : v≤j-1 := by
        apply Finset.sup_le
        intro i hi
        have no : ¬p^j∣h i := fun hd=>noMem ⟨i,mem_filter.mpr ⟨hi,hd⟩⟩
        have lt : (h i).factorization p<j :=
          lt_of_not_ge (fun le=>no ((hp.pow_dvd_iff_le_factorization (pos i hi)).mpr le))
        omega
      omega
  have cnt : ((Icc 1 K).filter (fun j=>0<m j)).card=v := by rw [levels]; simp
  have count : (v:ℝ) = ∑ j∈Icc 1 K,if 0<m j then (1:ℝ) else 0 := by
    rw [← sum_filter]
    simp [cnt]
  have product : ((∏ i∈S,h i).factorization p:ℝ) = ∑ j∈Icc 1 K,(m j:ℝ) := by
    exact_mod_cast sum_levels_map S h hp pos bound
  rw [group_lcm_factorization S h p pos,product]
  change (∑ j∈Icc 1 K,(m j:ℝ))-(v:ℝ)=_
  rw [count,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  by_cases z : 0<m j
  · rw [if_pos z,max_eq_left]
    exact sub_nonneg.mpr (by exact_mod_cast (Nat.succ_le_of_lt z))
  · have zero : m j=0 := by omega
    rw [if_neg z]
    change (m j:ℝ)-0=max ((m j:ℝ)-1) 0
    simp [zero]

end Erdos708
