import Erdos708.MultipleCounts

namespace Erdos708
open Finset

def Unitary (d a : ℕ) : Prop := d ∣ a ∧ d.Coprime (a/d)

instance (d a : ℕ) : Decidable (Unitary d a) :=
  inferInstanceAs (Decidable (d ∣ a ∧ d.Coprime (a/d)))

/-- A unitary divisor preserves full exponents on its prime support. -/
theorem unitary_iff_exponents {d a : ℕ} (apos : 0 < a) (div : d ∣ a) :
    Unitary d a ↔ ∀ p ∈ d.primeFactors, d.factorization p = a.factorization p := by
  classical
  constructor
  · intro h p hp
    have eq := Nat.factorization_eq_of_coprime_left h.2
      (Nat.mem_primeFactors_iff_mem_primeFactorsList.mp hp)
    rw [Nat.mul_comm, Nat.div_mul_cancel div] at eq
    exact eq.symm
  · intro ex
    refine ⟨div,?_⟩
    by_contra no
    obtain ⟨p,hp,pd,pq⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    have dp := Nat.pos_of_dvd_of_pos div apos
    have qp := Nat.div_pos (Nat.le_of_dvd apos div) dp
    have inc := hp.factorization_pos_of_dvd qp.ne' pq
    have eq := congrArg (fun f : ℕ →₀ ℕ => f p)
      (Nat.factorization_mul dp.ne' qp.ne')
    rw [Nat.mul_comm d, Nat.div_mul_cancel div] at eq
    simp only [Finsupp.add_apply] at eq
    have same := ex p (Nat.mem_primeFactors.mpr ⟨hp,pd,dp.ne'⟩)
    omega

/-- Apply exponent preservation along a chain of unitary divisors. -/
theorem unitary_trans {d b a : ℕ} (apos : 0 < a) (db : Unitary d b) (ba : Unitary b a) :
    Unitary d a := by
  have bp := Nat.pos_of_dvd_of_pos ba.1 apos
  apply (unitary_iff_exponents apos (db.1.trans ba.1)).mpr
  intro p hp
  have ⟨prime,pd,_⟩ := Nat.mem_primeFactors.mp hp
  exact ((unitary_iff_exponents bp db.1).mp db p hp).trans
    ((unitary_iff_exponents apos ba.1).mp ba p
      (Nat.mem_primeFactors.mpr ⟨prime,pd.trans db.1,bp.ne'⟩))

/-- The gcd of two compatible positive labels is unitary in each label. -/
theorem compatible_gcd_unitary {z k : ℕ} (hz : 0 < z) (hk : 0 < k)
    (compatible : ∀ p ∈ z.primeFactors, p ∈ k.primeFactors →
      z.factorization p = k.factorization p) :
    Unitary (z.gcd k) z ∧ Unitary (z.gcd k) k := by
  have dz := Nat.gcd_dvd_left z k
  have dk := Nat.gcd_dvd_right z k
  have ex (p : ℕ) (hp : p ∈ (z.gcd k).primeFactors) :
      z.factorization p = k.factorization p := by
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hp
    exact compatible p (Nat.mem_primeFactors.mpr ⟨prime,div.trans dz,hz.ne'⟩)
      (Nat.mem_primeFactors.mpr ⟨prime,div.trans dk,hk.ne'⟩)
  constructor
  · apply (unitary_iff_exponents hz dz).mpr
    intro p hp
    simp [Nat.factorization_gcd hz.ne' hk.ne', Finsupp.inf_apply, ← ex p hp]
  · apply (unitary_iff_exponents hk dk).mpr
    intro p hp
    simp [Nat.factorization_gcd hz.ne' hk.ne', Finsupp.inf_apply, ex p hp]

def unitaryFrequency (A : Finset ℕ) (d : ℕ) : ℕ := (A.filter (Unitary d)).card

/-- At the extraction of z, a later compatible collision yields a proper
unitary divisor t of z below the frequency threshold. -/
theorem earlier_collision_light {A D : Finset ℕ} {a z k W : ℕ}
    (apos : 0 < a) (hz : 0 < z) (ka : Unitary k a)
    (survives : ¬ Unitary z a)
    (closed : ∀ t, 1 < t → Unitary t z → t ∈ D)
    (least : ∀ t ∈ D, t < z → t * unitaryFrequency A t < W)
    (compatible : ∀ p ∈ z.primeFactors, p ∈ k.primeFactors →
      z.factorization p = k.factorization p)
    (overlap : 1 < z.gcd k) :
    Unitary (z.gcd k) a ∧ z.gcd k * unitaryFrequency A (z.gcd k) < W := by
  have ku := compatible_gcd_unitary hz (Nat.pos_of_dvd_of_pos ka.1 apos) compatible
  have ta := unitary_trans apos ku.2 ka
  have lt := lt_of_le_of_ne (Nat.le_of_dvd hz ku.1.1) (fun eq => survives (eq ▸ ta))
  exact ⟨ta,least _ (closed _ overlap ku.1) lt⟩

/-- For one fixed label, group counted collision occurrences by their gcd.
Each bucket uses at most two positions per remaining source row. -/
theorem light_gcd_sum {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (S : Finset ι)
    (row label : ι → ℕ) (z W : ℕ) (hz : 0 < z)
    (inA : ∀ i ∈ S, row i ∈ A)
    (slots : ∀ a ∈ A, (S.filter (fun i => row i = a)).card ≤ 2)
    (light : ∀ i ∈ S, Unitary (z.gcd (label i)) (row i) ∧
      z.gcd (label i) * unitaryFrequency A (z.gcd (label i)) < W) :
    (∑ i ∈ S, z.gcd (label i)) ≤
      ((window 0 z).filter (· ∣ z)).card * (2*W) := by
  let g := fun i => z.gcd (label i)
  let D := (window 0 z).filter (· ∣ z)
  have maps (i) (_ : i ∈ S) : g i ∈ D := by
    have d := Nat.gcd_dvd_left z (label i)
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.gcd_pos_of_pos_left _ hz,
      by simpa using Nat.le_of_dvd hz d⟩,d⟩
  change (∑ i ∈ S, g i) ≤ D.card * (2*W)
  rw [← sum_fiberwise_of_maps_to maps g, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro t ht
  let B := S.filter (fun i => g i = t)
  change (∑ i ∈ B, g i) ≤ 2*W
  calc
    _ = B.card * t := by
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun i hi => (mem_filter.mp hi).2
    _ ≤ 2*W := by
      rcases B.eq_empty_or_nonempty with empty | ⟨i,hi⟩
      · simp [empty]
      obtain ⟨is,eq⟩ := mem_filter.mp hi
      have small := (light i is).2
      change g i * unitaryFrequency A (g i) < W at small
      rw [eq] at small
      have bucket : B.card ≤ 2 * unitaryFrequency A t := by
        apply card_le_mul_card_image_of_maps_to (f := row)
        · intro i hi
          obtain ⟨hs,e⟩ := mem_filter.mp hi
          have u : Unitary (g i) (row i) := (light i hs).1
          exact mem_filter.mpr ⟨inA i hs,e ▸ u⟩
        · intro a ha
          refine (card_le_card ?_).trans (slots a (mem_filter.mp ha).1)
          intro i hi
          obtain ⟨hb,er⟩ := mem_filter.mp hi
          exact mem_filter.mpr ⟨(mem_filter.mp hb).1,er⟩
      calc
        _ ≤ (2 * unitaryFrequency A t) * t := Nat.mul_le_mul_right _ bucket
        _ = 2 * (t * unitaryFrequency A t) := by ac_rfl
        _ ≤ _ := Nat.mul_le_mul_left _ small.le

/-- The least heavy divisor at a nonterminal extraction step. -/
theorem least_heavy_unitary (A D : Finset ℕ) (W : ℕ)
    (existsHeavy : ∃ t ∈ D, W ≤ t*unitaryFrequency A t) :
    ∃ z ∈ D, W ≤ z*unitaryFrequency A z ∧
      ∀ t ∈ D, t < z → t*unitaryFrequency A t < W := by
  let H := D.filter (fun d => W ≤ d*unitaryFrequency A d)
  have ne : H.Nonempty := by
    obtain ⟨t,ht,hw⟩ := existsHeavy
    exact ⟨t, mem_filter.mpr ⟨ht,hw⟩⟩
  let z := H.min' ne
  obtain ⟨zd,zw⟩ := mem_filter.mp (H.min'_mem ne)
  refine ⟨z,zd,zw,?_⟩
  intro t td lt
  exact lt_of_not_ge (fun heavy => (not_le_of_gt lt) (H.min'_le _ (mem_filter.mpr ⟨td,heavy⟩)))

/-- Uniform per-occurrence bound for a main label against later main or
final labels. S is the set of counted positions after the extraction. -/
theorem later_label_gcd_sum {ι : Type*} [DecidableEq ι] (A D : Finset ℕ) (S : Finset ι)
    (row label : ι → ℕ) (z W : ℕ) (hz : 0 < z)
    (inA : ∀ i ∈ S, row i ∈ A)
    (slots : ∀ a ∈ A, (S.filter (fun i => row i = a)).card ≤ 2)
    (closed : ∀ t, 1 < t → Unitary t z → t ∈ D)
    (least : ∀ t ∈ D, t < z → t * unitaryFrequency A t < W)
    (later : ∀ i ∈ S, 0 < row i ∧ Unitary (label i) (row i) ∧ ¬ Unitary z (row i))
    (compat : ∀ i ∈ S, ∀ p ∈ z.primeFactors, p ∈ (label i).primeFactors →
      z.factorization p = (label i).factorization p)
    (overlap : ∀ i ∈ S, 1 < z.gcd (label i)) :
    (∑ i ∈ S, z.gcd (label i)) ≤ ((window 0 z).filter (· ∣ z)).card * (2*W) := by
  apply light_gcd_sum A S row label z W hz inA slots
  intro i hi
  obtain ⟨pos,u,survives⟩ := later i hi
  exact earlier_collision_light pos hz u survives closed least (compat i hi) (overlap i hi)

/-- After the extraction stops, the same bound holds without a survival
restriction, since every eligible divisor is below the threshold. -/
theorem terminal_label_gcd_sum {ι : Type*} [DecidableEq ι] (A D : Finset ℕ) (S : Finset ι)
    (row label : ι → ℕ) (z W : ℕ) (hz : 0 < z)
    (inA : ∀ i ∈ S, row i ∈ A)
    (slots : ∀ a ∈ A, (S.filter (fun i => row i = a)).card ≤ 2)
    (closed : ∀ t, 1 < t → Unitary t z → t ∈ D)
    (stopped : ∀ t ∈ D, t * unitaryFrequency A t < W)
    (unitary : ∀ i ∈ S, 0 < row i ∧ Unitary (label i) (row i))
    (compat : ∀ i ∈ S, ∀ p ∈ z.primeFactors, p ∈ (label i).primeFactors →
      z.factorization p = (label i).factorization p)
    (overlap : ∀ i ∈ S, 1 < z.gcd (label i)) :
    (∑ i ∈ S, z.gcd (label i)) ≤ ((window 0 z).filter (· ∣ z)).card * (2*W) := by
  apply light_gcd_sum A S row label z W hz inA slots
  intro i hi
  obtain ⟨pos,u⟩ := unitary i hi
  have gcd := compatible_gcd_unitary hz (Nat.pos_of_dvd_of_pos u.1 pos) (compat i hi)
  exact ⟨unitary_trans pos gcd.2 u,stopped _ (closed _ (overlap i hi) gcd.1)⟩

/-- A trace of least-heavy selections. Each transition deletes precisely
the rows divisible by the selected label in the unitary sense. -/
inductive ExtractionTrace (D : Finset ℕ) (W : ℕ) :
    Finset ℕ → List ℕ → Finset ℕ → Prop
  | stop {A} (light : ∀ t ∈ D, t * unitaryFrequency A t < W) :
      ExtractionTrace D W A [] A
  | step {A Z R z}
      (eligible : z ∈ D) (heavy : W ≤ z * unitaryFrequency A z)
      (least : ∀ t ∈ D, t < z → t * unitaryFrequency A t < W)
      (tail : ExtractionTrace D W (A.filter (fun a => ¬ Unitary z a)) Z R) :
      ExtractionTrace D W A (z :: Z) R

/-- Positive thresholds yield a terminating extraction. A selected group
is nonempty, so the remaining source set strictly decreases. -/
theorem extraction_trace_exists (D A : Finset ℕ) (W : ℕ) (pos : 0 < W) :
    ∃ Z R, ExtractionTrace D W A Z R := by
  classical
  induction A using Finset.strongInduction with
  | H A ih =>
    by_cases heavy : ∃ t ∈ D, W ≤ t*unitaryFrequency A t
    · obtain ⟨z,zd,zh,zmin⟩ := least_heavy_unitary A D W heavy
      have positive : 0 < unitaryFrequency A z :=
        Nat.pos_of_mul_pos_left (pos.trans_le zh)
      obtain ⟨a,ha⟩ := card_pos.mp positive
      have yes := mem_filter.mp ha
      have smaller : A.filter (fun a => ¬ Unitary z a) ⊂ A := by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨filter_subset _ _,?_⟩
        intro eq
        have member : a ∈ A.filter (fun a => ¬ Unitary z a) := eq.symm ▸ yes.1
        exact (mem_filter.mp member).2 yes.2
      obtain ⟨Z,R,trace⟩ := ih _ smaller
      exact ⟨z :: Z,R,ExtractionTrace.step zd zh zmin trace⟩
    · exact ⟨[],A,ExtractionTrace.stop fun t ht => lt_of_not_ge (fun h => heavy ⟨t,ht,h⟩)⟩

/-- All terminal rows are present at every preceding stage. -/
theorem extraction_terminal_subset {D A R : Finset ℕ} {W : ℕ} {Z : List ℕ}
    (trace : ExtractionTrace D W A Z R) : R ⊆ A := by
  induction trace with
  | stop => exact Finset.Subset.rfl
  | step _ _ _ _ ih => exact ih.trans (filter_subset _ _)

/-- The positive extraction threshold is not attained at the terminal state. -/
theorem extraction_terminal_light {D A R : Finset ℕ} {W : ℕ} {Z : List ℕ}
    (trace : ExtractionTrace D W A Z R) :
    ∀ t ∈ D, t * unitaryFrequency R t < W := by
  induction trace with
  | stop h => exact h
  | step _ _ _ _ ih => exact ih

end Erdos708
