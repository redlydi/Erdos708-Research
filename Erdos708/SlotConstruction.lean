import Erdos708.Extraction
import Erdos708.Collision

namespace Erdos708
open Finset

/-- The order counts extraction steps backwards, with zero for terminal
rows. For each main row, the source set at its extraction is retained. -/
structure ExtractionOrder (A D : Finset ℕ) (W : ℕ) (main : ℕ → Option ℕ) where
  rank : ℕ → ℕ
  before : ℕ → Finset ℕ
  zero_iff : ∀ a ∈ A, rank a = 0 ↔ main a = none
  same_rank : ∀ a ∈ A, ∀ b ∈ A, rank a = rank b → main a = main b
  least : ∀ a ∈ A, ∀ d, main a = some d →
    ∀ t ∈ D, t < d → t * unitaryFrequency (before a) t < W
  later : ∀ a ∈ A, ∀ b ∈ A, ∀ d,
    main a = some d → rank b < rank a → b ∈ before a ∧ ¬ Unitary d b

/-- Each row belongs to its first selected group, or to the terminal set.
The fibres of the chosen label map retain the size used at extraction. -/
theorem extraction_group_map_ordered {D A R : Finset ℕ} {W : ℕ} {Z : List ℕ}
    (trace : ExtractionTrace D W A Z R) :
    ∃ main : ℕ → Option ℕ,
      (∀ a ∈ A, main a = none ↔ a ∈ R) ∧
      (∀ a ∈ A, ∀ d, main a = some d → d ∈ D ∧ Unitary d a) ∧
      (∀ d, (A.filter (fun a => main a = some d)).Nonempty →
        W ≤ d * (A.filter (fun a => main a = some d)).card) ∧
      ∃ order : ExtractionOrder A D W main, ∀ a ∈ A, order.rank a ≤ Z.length := by
  classical
  induction trace with
  | @stop A light =>
    exact ⟨fun _ => none, by simp_all, by simp, by simp,
      ⟨fun _ => 0, fun _ => A, by simp, by simp, by simp, by simp⟩, by simp⟩
  | @step A Z R z eligible heavy least tail ih =>
    obtain ⟨f,terminal,unitary,freq,old,oldBound⟩ := ih
    let B := A.filter (fun a => ¬ Unitary z a)
    let main := fun a => if Unitary z a then some z else f a
    have rsub : R ⊆ B := extraction_terminal_subset tail
    refine ⟨main,?_,?_,?_,?_⟩
    · intro a ha
      by_cases u : Unitary z a
      · have out : a ∉ R := fun hr => (mem_filter.mp (rsub hr)).2 u
        simp [main,u,out]
      · simpa [main,u] using terminal a (mem_filter.mpr ⟨ha,u⟩)
    · intro a ha d h
      by_cases u : Unitary z a
      · have eq : z = d := by simpa [main,u] using h
        exact eq ▸ ⟨eligible,u⟩
      · apply unitary a (mem_filter.mpr ⟨ha,u⟩) d
        simpa [main,u] using h
    · intro d ne
      by_cases eq : d = z
      · subst d
        have same : A.filter (fun a => main a = some z) = A.filter (Unitary z) := by
          ext a
          simp only [mem_filter]
          refine and_congr_right (fun ha => ?_)
          by_cases u : Unitary z a
          · simp [main,u]
          · have no : f a ≠ some z := fun e => u (unitary a (mem_filter.mpr ⟨ha,u⟩) z e).2
            simp [main,u,no]
        rwa [same]
      · have same : A.filter (fun a => main a = some d) = B.filter (fun a => f a = some d) := by
          ext a
          by_cases u : Unitary z a <;> simp [main,B,u,Ne.symm eq]
        rw [same] at ne ⊢
        exact freq d ne

    · let rank := fun a => if Unitary z a then Z.length+1 else old.rank a
      let before := fun a => if Unitary z a then A else old.before a
      have rankBound (a) (ha : a ∈ A) (no : ¬ Unitary z a) := oldBound a
        (show a ∈ B from mem_filter.mpr ⟨ha,no⟩)
      refine ⟨⟨rank,before,?_,?_,?_,?_⟩,?_⟩
      · intro a ha
        by_cases u : Unitary z a
        · simp [rank,main,u]
        · simpa [rank,main,u] using old.zero_iff a (mem_filter.mpr ⟨ha,u⟩)
      · intro a ha b hb eq
        by_cases u : Unitary z a <;> by_cases v : Unitary z b
        · simp [main,u,v]
        · have e : Z.length+1 = old.rank b := by simpa [rank,u,v] using eq
          have := rankBound b hb v
          omega
        · have e : old.rank a = Z.length+1 := by simpa [rank,u,v] using eq
          have := rankBound a ha u
          omega
        · exact by
            simpa [main,u,v] using old.same_rank a (mem_filter.mpr ⟨ha,u⟩)
              b (mem_filter.mpr ⟨hb,v⟩) (by simpa [rank,u,v] using eq)
      · intro a ha d h t td lt
        by_cases u : Unitary z a
        · have eq : z = d := by simpa [main,u] using h
          subst d
          simpa [before,u] using least t td lt
        · simpa [before,u] using old.least a (mem_filter.mpr ⟨ha,u⟩) d
            (by simpa [main,u] using h) t td lt
      · intro a ha b hb d h lt
        by_cases u : Unitary z a <;> by_cases v : Unitary z b
        · simp [rank,u,v] at lt
        · have eq : z = d := by simpa [main,u] using h
          subst d
          exact ⟨by simpa [before,u] using hb,v⟩
        · have e : Z.length+1 < old.rank a := by simpa [rank,u,v] using lt
          have := rankBound a ha u
          omega
        · simpa [before,u] using old.later a (mem_filter.mpr ⟨ha,u⟩)
            b (mem_filter.mpr ⟨hb,v⟩) d (by simpa [main,u] using h)
            (by simpa [rank,u,v] using lt)
      · intro a ha
        by_cases u : Unitary z a
        · simp [rank,u]
        · simpa [rank,u] using (rankBound a ha u).trans (Nat.le_succ _)

/-- The group map forgets the chronological data when only its fibres
and the terminal set are needed. -/
theorem extraction_group_map {D A R : Finset ℕ} {W : ℕ} {Z : List ℕ}
    (trace : ExtractionTrace D W A Z R) :
    ∃ main : ℕ → Option ℕ,
      (∀ a ∈ A, main a = none ↔ a ∈ R) ∧
      (∀ a ∈ A, ∀ d, main a = some d → d ∈ D ∧ Unitary d a) ∧
      (∀ d, (A.filter (fun a => main a = some d)).Nonempty →
        W ≤ d * (A.filter (fun a => main a = some d)).card) := by
  obtain ⟨main,terminal,unitary,heavy,_⟩ := extraction_group_map_ordered trace
  exact ⟨main,terminal,unitary,heavy⟩

/-- The complementary factor to a unitary divisor is itself unitary. -/
theorem unitary_complement {a d : ℕ} (apos : 0 < a) (u : Unitary d a) :
    Unitary (a/d) a := by
  have dpos := Nat.pos_of_dvd_of_pos u.1 apos
  have qpos := Nat.div_pos (Nat.le_of_dvd apos u.1) dpos
  have eq := Nat.div_mul_cancel u.1
  refine ⟨⟨d,eq.symm⟩,?_⟩
  have cancel : a/(a/d) = d := (Nat.div_eq_of_eq_mul_right qpos eq.symm)
  rw [cancel]
  exact u.2.symm

/-- A coprime factorisation assigns each full prime-power demand to one
of its factors. In particular no exponent is split across the two slots. -/
theorem prime_power_owned {a d e p j : ℕ} (pos : 0 < a) (eq : a = d*e)
    (cop : d.Coprime e) (hp : p.Prime) (hj : 0 < j) (div : p^j ∣ a) :
    p^j ∣ d ∨ p^j ∣ e := by
  have dep : 0 < d*e := eq ▸ pos
  have dp := Nat.pos_of_mul_pos_right dep
  have ep := Nat.pos_of_mul_pos_left dep
  have pd := (dvd_pow_self p hj.ne').trans div
  rw [eq] at pd
  have de : p^j ∣ d*e := eq ▸ div
  have demand := (hp.pow_dvd_iff_le_factorization dep.ne').mp de
  rcases hp.dvd_mul.mp pd with l | r
  · have ez := Nat.factorization_eq_of_coprime_left cop
      ((Nat.mem_primeFactorsList dp.ne').mpr ⟨hp,l⟩)
    left
    exact (hp.pow_dvd_iff_le_factorization dp.ne').mpr
      (ez ▸ demand)
  · have ez := Nat.factorization_eq_of_coprime_right cop
      ((Nat.mem_primeFactorsList ep.ne').mpr ⟨hp,r⟩)
    right
    exact (hp.pow_dvd_iff_le_factorization ep.ne').mpr
      (ez ▸ demand)

/-- For distinct prime bases the whole-power blocks are coprime, even
if the atom sizes have very different magnitudes. -/
theorem atom_products_coprime (a : ℕ) {G T : Finset ℕ}
    (gs : G ⊆ a.primeFactors) (ts : T ⊆ a.primeFactors) (dis : Disjoint G T) :
    (G.prod (fun p => p^a.factorization p)).Coprime
      (T.prod (fun p => p^a.factorization p)) := by
  apply Nat.coprime_prod_left_iff.mpr
  intro p hp
  apply Nat.coprime_prod_right_iff.mpr
  intro q hq
  exact Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors (gs hp))
    (Nat.prime_of_mem_primeFactors (ts hq)) (fun e => disjoint_left.mp dis hp (e ▸ hq))

private theorem unitary_of_pair {a d e : ℕ} (pos : 0 < a) (eq : d*e = a)
    (cop : d.Coprime e) : Unitary d a := by
  have div : d ∣ a := ⟨e,eq.symm⟩
  have dp := Nat.pos_of_dvd_of_pos div pos
  exact ⟨div,by rw [Nat.div_eq_of_eq_mul_right dp eq.symm]; exact cop⟩

/-- The square bound from assigning whole prime powers to two products. -/
def AtomSquareBound (M h : ℕ) : Prop :=
  ∀ p ∈ h.primeFactors, h^2 ≤ M * p^h.factorization p

/-- A unitary divisor of a block keeps its full atoms and can only
decrease the left side of the square bound. -/
theorem atom_square_bound_of_unitary {M d b : ℕ} (pos : 0 < b)
    (u : Unitary d b) (bound : AtomSquareBound M b) : AtomSquareBound M d := by
  intro p hp
  obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
  have eq := (unitary_iff_exponents pos u.1).mp u p hp
  rw [eq]
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd pos u.1) 2).trans
    (bound p (Nat.mem_primeFactors.mpr ⟨prime,div.trans u.1,pos.ne'⟩))

/-- The arithmetic split produces two coprime factors. Each factor whose
block has at least two bases obeys the corresponding cube bound. -/
theorem coprime_block_split_with_atoms (a : ℕ) (pos : 0 < a) :
    ∃ d e : ℕ, d*e = a ∧ d.Coprime e ∧
      (2 ≤ d.primeFactors.card → d^3 ≤ a^2) ∧
      (2 ≤ e.primeFactors.card → e^3 ≤ a^2) ∧
      AtomSquareBound a d ∧ AtomSquareBound a e := by
  obtain ⟨G,T,dis,un,mul,bd⟩ := prime_power_atom_split a pos
  let x := fun (p : ℕ) => p^a.factorization p
  have gs : G ⊆ a.primeFactors := un ▸ subset_union_left
  have ts : T ⊆ a.primeFactors := un ▸ subset_union_right
  have support (B : Finset ℕ) (bs : B ⊆ a.primeFactors) : (B.prod x).primeFactors ⊆ B := by
    intro p hp
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
    have witness (U : Finset ℕ) (d : p ∣ U.prod x) : ∃ q ∈ U, p ∣ x q := by
      induction U using Finset.induction_on with
      | empty =>
        have one : p ∣ 1 := by simpa using d
        exact (prime.not_dvd_one one).elim
      | @insert q U fresh ih =>
        rw [prod_insert fresh] at d
        rcases prime.dvd_mul.mp d with dq | du
        · exact ⟨q,mem_insert_self ..,dq⟩
        · obtain ⟨r,hr,dr⟩ := ih du
          exact ⟨r,mem_insert_of_mem hr,dr⟩
    obtain ⟨q,hq,pq⟩ := witness B div
    have qprime := Nat.prime_of_mem_primeFactors (bs hq)
    have pq' := prime.dvd_of_dvd_pow pq
    exact (Nat.prime_dvd_prime_iff_eq prime qprime).mp pq' ▸ hq
  have cop := atom_products_coprime a gs ts dis
  have left := unitary_of_pair pos mul cop
  have right := unitary_of_pair pos ((Nat.mul_comm _ _).trans mul) cop.symm
  have square (B : Finset ℕ) (bs : B ⊆ a.primeFactors) (hb : B ∈ [G,T])
      (u : Unitary (B.prod x) a) : AtomSquareBound a (B.prod x) := by
    intro p hp
    rw [(unitary_iff_exponents pos u.1).mp u p hp]
    exact (bd B hb).1 p (support B bs hp)
  refine ⟨G.prod x,T.prod x,mul,cop,?_,?_,square G gs (by simp) left,
    square T ts (by simp) right⟩
  · intro hm
    exact (bd G (by simp)).2 (hm.trans (card_le_card (support G gs)))
  · intro hm
    exact (bd T (by simp)).2 (hm.trans (card_le_card (support T ts)))

/-- The coprime split with only the mixed-block cube bounds exposed. -/
theorem coprime_block_split (a : ℕ) (pos : 0 < a) :
    ∃ d e : ℕ, d*e = a ∧ d.Coprime e ∧
      (2 ≤ d.primeFactors.card → d^3 ≤ a^2) ∧
      (2 ≤ e.primeFactors.card → e^3 ≤ a^2) := by
  obtain ⟨d,e,mul,cop,dl,er,_,_⟩ := coprime_block_split_with_atoms a pos
  exact ⟨d,e,mul,cop,dl,er⟩

/-- The additional labels of an extracted group are distinct and the
cofactor set has exactly the size used by the heavy-divisor test. -/
theorem extracted_cofactors_card (B : Finset ℕ) (d M : ℕ)
    (bounds : ∀ a ∈ B, 0 < a ∧ a ≤ M)
    (unitary : ∀ a ∈ B, Unitary d a) :
    (B.image (· / d)).card = B.card ∧ B.image (· / d) ⊆ window 0 (M/d) := by
  constructor
  · apply card_image_of_injOn
    intro a ha b hb eq
    exact (Nat.div_mul_cancel (unitary a ha).1).symm.trans
      ((congrArg (· * d) eq).trans (Nat.div_mul_cancel (unitary b hb).1))
  · intro q hq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hq
    have u := unitary a ha
    obtain ⟨apos,am⟩ := bounds a ha
    have dp := Nat.pos_of_dvd_of_pos u.1 apos
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd apos u.1) dp, by simpa using (Nat.div_le_div_right am : a/d ≤ M/d)⟩

/-- An eligible divisor is a nontrivial unitary divisor of a mixed
block in the original split. -/
noncomputable def eligibleDivisors (A : Finset ℕ) (M : ℕ) (left right : ℕ → ℕ) : Finset ℕ :=
  (window 0 M).filter fun d => 1 < d ∧
    ∃ a ∈ A, ∃ b ∈ [left a,right a], 2 ≤ b.primeFactors.card ∧ Unitary d b

/-- Eligibility is inherited by nontrivial unitary divisors. -/
theorem eligibleDivisors_closed {A : Finset ℕ} {M d t : ℕ} {left right : ℕ → ℕ}
    (mem : d ∈ eligibleDivisors A M left right) (nt : 1 < t) (u : Unitary t d) :
    t ∈ eligibleDivisors A M left right := by
  classical
  unfold eligibleDivisors at mem ⊢
  obtain ⟨di,_,a,ha,b,hb,mixed,db⟩ := mem_filter.mp mem
  have dp := (mem_Ioc.mp di).1
  have bp : 0 < b := by
    by_contra no
    have bz : b = 0 := by omega
    simp [bz] at mixed
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(Nat.le_of_dvd dp u.1).trans
    (mem_Ioc.mp di).2⟩,nt,a,ha,b,hb,mixed,unitary_trans bp u db⟩

/-- Eligible divisors inherit the cube bound of their parent mixed block. -/
theorem eligibleDivisors_cube {A : Finset ℕ} {M d : ℕ} {left right : ℕ → ℕ}
    (mem : d ∈ eligibleDivisors A M left right)
    (mixedBound : ∀ a ∈ A, ∀ b ∈ [left a,right a], 2 ≤ b.primeFactors.card → b^3 ≤ M^2) :
    d^3 ≤ M^2 := by
  classical
  obtain ⟨_,_,a,ha,b,hb,mixed,db⟩ := mem_filter.mp mem
  have pos : 0 < b := by
    by_contra no
    have bz : b = 0 := by omega
    simp [bz] at mixed
  exact (Nat.pow_le_pow_left (Nat.le_of_dvd pos db.1) 3).trans (mixedBound a ha b hb mixed)

/-- Every cofactor selected in a heavy group is at most Mn/W,
expressed by the equivalent integral multiplication bound. -/
theorem heavy_group_cofactor_bound (A : Finset ℕ) (main : ℕ → Option ℕ)
    (M W a d : ℕ) (ha : a ∈ A) (selected : main a = some d) (am : a ≤ M)
    (heavy : ∀ d, (A.filter (fun a => main a = some d)).Nonempty →
      W ≤ d*(A.filter (fun a => main a = some d)).card) :
    (a/d)*W ≤ M*A.card := by
  let G := A.filter (fun a => main a = some d)
  have size := heavy d ⟨a,mem_filter.mpr ⟨ha,selected⟩⟩
  change W ≤ d*G.card at size
  calc
    _ ≤ (a/d)*(d*G.card) := Nat.mul_le_mul_left _ size
    _ = ((a/d)*d)*G.card := by rw [Nat.mul_assoc]
    _ ≤ M*A.card := Nat.mul_le_mul ((Nat.div_mul_le_self a d).trans am)
      (card_le_card (filter_subset _ _))

/-- The two slots attached to each source row, with the estimates required
for the asymptotic placement stage. -/
structure ExtractedSlots (A : Finset ℕ) (M W : ℕ) where
  left : ℕ → ℕ
  right : ℕ → ℕ
  main : ℕ → Option ℕ
  terminal : Finset ℕ
  eligible : Finset ℕ
  product : ∀ a ∈ A, left a * right a = a
  coprime : ∀ a ∈ A, (left a).Coprime (right a)
  terminal_iff : ∀ a ∈ A, main a = none ↔ a ∈ terminal
  terminal_light : ∀ d ∈ eligible, d*unitaryFrequency terminal d < W
  closed : ∀ d ∈ eligible, ∀ t, 1 < t → Unitary t d → t ∈ eligible
  extracted : ∀ a ∈ A, ∀ d, main a = some d →
    left a = d ∧ right a = a/d ∧ d ∈ eligible ∧ d^3 ≤ M^2 ∧ (a/d)*W ≤ M*A.card
  terminal_mixed : ∀ a ∈ A, a ∈ terminal → ∀ b ∈ [left a,right a],
    2 ≤ b.primeFactors.card → b ∈ eligible ∧ b^3 ≤ M^2
  eligible_atoms : ∀ d ∈ eligible, AtomSquareBound M d
  chronology : ExtractionOrder A eligible W main
  group_heavy : ∀ d, (A.filter (fun a => main a = some d)).Nonempty →
    W ≤ d*(A.filter (fun a => main a = some d)).card

/-- Construct the two arithmetic labels in each row by extracting
least-heavy groups and retaining the original split on surviving rows. -/
theorem extracted_slots_exists (A : Finset ℕ) (M W : ℕ) (wpos : 0 < W)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M) :
    Nonempty (ExtractedSlots A M W) := by
  classical
  have split (a : ℕ) : ∃ d e : ℕ, a ∈ A → d*e = a ∧ d.Coprime e ∧
      (2 ≤ d.primeFactors.card → d^3 ≤ a^2) ∧ (2 ≤ e.primeFactors.card → e^3 ≤ a^2) ∧
      AtomSquareBound a d ∧ AtomSquareBound a e := by
    by_cases ha : a ∈ A
    · obtain ⟨d,e,props⟩ := coprime_block_split_with_atoms a (bounds a ha).1
      exact ⟨d,e,fun _ => props⟩
    · exact ⟨1,1,fun h => (ha h).elim⟩
  choose L R original using split
  let D := eligibleDivisors A M L R
  obtain ⟨Z,T,trace⟩ := extraction_trace_exists D A W wpos
  obtain ⟨main,terminal,unitary,heavy,order,_⟩ := extraction_group_map_ordered trace
  let left := fun a => (main a).getD (L a)
  let right := fun a => match main a with
    | none => R a
    | some d => a/d
  have blockBound (a : ℕ) (ha : a ∈ A) (b : ℕ) (hb : b ∈ [L a,R a])
      (mixed : 2 ≤ b.primeFactors.card) : b^3 ≤ M^2 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact ((original a ha).2.2.1 mixed).trans (Nat.pow_le_pow_left (bounds a ha).2 2)
    · exact ((original a ha).2.2.2.1 mixed).trans (Nat.pow_le_pow_left (bounds a ha).2 2)
  refine ⟨⟨left,right,main,T,D,?_,?_,terminal,extraction_terminal_light trace,?_,?_,?_,?_,order,heavy⟩⟩
  · intro a ha
    cases hm : main a with
    | none => simpa [left,right,hm] using (original a ha).1
    | some d =>
      simpa [left,right,hm,Nat.mul_comm] using Nat.div_mul_cancel (unitary a ha d hm).2.1
  · intro a ha
    cases hm : main a with
    | none => simpa [left,right,hm] using (original a ha).2.1
    | some d => simpa [left,right,hm] using (unitary a ha d hm).2.2
  · intro d hd t ht tu
    exact eligibleDivisors_closed hd ht tu
  · intro a ha d hd
    have mem := (unitary a ha d hd).1
    exact ⟨by simp [left,hd],by simp [right,hd],mem,eligibleDivisors_cube mem blockBound,
      heavy_group_cofactor_bound A main M W a d ha hd (bounds a ha).2 heavy⟩
  · intro a ha atT b hb mixed
    have hm := (terminal a ha).mpr atT
    have inB : b ∈ [L a,R a] := by simpa [left,right,hm] using hb
    have own : Unitary b a := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inB
      rcases inB with rfl | rfl
      · exact unitary_of_pair (bounds a ha).1 (original a ha).1 (original a ha).2.1
      · exact unitary_of_pair (bounds a ha).1
          ((Nat.mul_comm _ _).trans (original a ha).1) (original a ha).2.1.symm
    have bp := Nat.pos_of_dvd_of_pos own.1 (bounds a ha).1
    have bne : 1 < b := by
      by_contra no
      have eq : b = 1 := by omega
      simp [eq] at mixed
    have u : Unitary b b := by simp [Unitary,Nat.div_self bp]
    have mem : b ∈ D := mem_filter.mpr ⟨mem_Ioc.mpr ⟨bp,by
      simpa using (Nat.le_of_dvd (bounds a ha).1 own.1).trans (bounds a ha).2⟩,
      bne,a,ha,b,inB,mixed,u⟩
    exact ⟨mem,blockBound a ha b inB mixed⟩

  · intro d hd
    obtain ⟨_,_,a,ha,b,inB,hm,u⟩ := mem_filter.mp hd
    have bp : 0 < b := by
      by_contra no
      have bz : b = 0 := by omega
      simp [bz] at hm
    have atoms : AtomSquareBound a b := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at inB
      rcases inB with rfl | rfl
      · exact (original a ha).2.2.2.2.1
      · exact (original a ha).2.2.2.2.2
    intro p hp
    exact (atom_square_bound_of_unitary bp u atoms p hp).trans
      (Nat.mul_le_mul_right _ (bounds a ha).2)

/-- The constructed slots discharge the ownership hypothesis of the
covering-repair theorem on the actual source rows. -/
theorem extracted_slots_own_levels {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (a : ℕ) (ha : a ∈ A) (p j : ℕ) (prime : p.Prime) (pos : 0 < j) (div : p^j ∣ a) :
    ∃ i ∈ A ×ˢ (univ : Finset Bool), i.1 = a ∧
      p^j ∣ (if i.2 then slots.left i.1 else slots.right i.1) := by
  rcases prime_power_owned (bounds a ha).1 (slots.product a ha).symm
    (slots.coprime a ha) prime pos div with left | right
  · exact ⟨(a,true),mem_product.mpr ⟨ha,mem_univ _⟩,rfl,by simpa using left⟩
  · exact ⟨(a,false),mem_product.mpr ⟨ha,mem_univ _⟩,rfl,by simpa using right⟩

end Erdos708
