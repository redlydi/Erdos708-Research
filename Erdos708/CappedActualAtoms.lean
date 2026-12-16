import Erdos708.AnalyticFiniteInputs
import Erdos708.DenseAndRarePayments

namespace Erdos708
open Finset
noncomputable section

/-!
Source: `reports/03-transfer/erdos708-capped-prime-power-atoms.md`,
§§2, 4, 7 and 9. These are source applications to actual full atoms.
The prime cutoff is on the base, including on the target; the exponent
and atom value on the target have no upper bound.

Candidate pending parent-owned CI compilation and foundational audit.
The adaptive capped comparison, its upper-strip application and the
integer conclusion are not established by this file. The two open
research problems remain open.
-/

def cappedActualLoad (M : ℕ) (z : ℕ → ℝ) (b : ℕ) : ℝ :=
  ∑ p ∈ primesTo M, min (z p*(b.factorization p:ℝ)) 1

def cappedActualAtomPrice (z : ℕ → ℝ) (u : ℕ × ℕ) : ℝ :=
  min (z u.1*(u.2:ℝ)) 1

def cappedActualAtomValue (u : ℕ × ℕ) : ℕ := u.1^u.2

/-- A base supplies its one actual positive exponent, rather than all
dividing prime-power levels. -/
def cappedActualAtoms (M b : ℕ) : Finset (ℕ × ℕ) :=
  ((primesTo M).filter (fun p => 0 < b.factorization p)).image
    (fun p => (p,b.factorization p))

theorem mem_cappedActualAtoms (M b : ℕ) (u : ℕ × ℕ) :
    u ∈ cappedActualAtoms M b ↔
      u.1 ∈ primesTo M ∧ 0 < u.2 ∧ b.factorization u.1 = u.2 := by
  constructor
  · intro hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2,rfl⟩
  · rintro ⟨hp,hj,eq⟩
    apply mem_image.mpr
    refine ⟨u.1,mem_filter.mpr ⟨hp,by rwa [eq]⟩,?_⟩
    exact Prod.ext rfl eq

/-- §2: the sum over actual full atoms is exactly the original capped
witness, for arbitrary target valuations. -/
theorem capped_actual_atom_load (M b : ℕ) (z : ℕ → ℝ) :
    (cappedActualAtoms M b).sum (cappedActualAtomPrice z) =
      cappedActualLoad M z b := by
  classical
  unfold cappedActualAtoms
  rw [sum_image (fun p _ q _ eq => congrArg Prod.fst eq),sum_filter]
  apply sum_congr rfl
  intro p hp
  by_cases pos : 0 < b.factorization p
  · simp only [if_pos pos,cappedActualAtomPrice]
  · have zero : b.factorization p = 0 := by omega
    simp [pos,zero,cappedActualAtomPrice]

theorem capped_actual_atom_price_nonneg (M b : ℕ) (z : ℕ → ℝ)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p) :
    ∀ u ∈ cappedActualAtoms M b, 0 ≤ cappedActualAtomPrice z u := by
  intro u hu
  exact le_min (mul_nonneg (price u.1 ((mem_cappedActualAtoms M b u).mp hu).1)
    (Nat.cast_nonneg _)) (by norm_num)

/-- §§6,9: any collection of exact roots at a target point has different
bases and spends at most that point's actual capped load. -/
theorem capped_actual_exact_root_load (M b : ℕ) (z : ℕ → ℝ)
    (D : Finset (ℕ × ℕ))
    (price : ∀ p ∈ primesTo M, 0 ≤ z p)
    (exactRoots : ∀ u ∈ D,
      u.1 ∈ primesTo M ∧ 0 < u.2 ∧ b.factorization u.1 = u.2) :
    Set.InjOn Prod.fst (↑D : Set (ℕ × ℕ)) ∧
      D.sum (cappedActualAtomPrice z) ≤ cappedActualLoad M z b := by
  constructor
  · intro u hu v hv eq
    apply Prod.ext eq
    exact (exactRoots u hu).2.2.symm.trans
      ((congrArg (fun p => b.factorization p) eq).trans (exactRoots v hv).2.2)
  · rw [← capped_actual_atom_load M b z]
    exact sum_le_sum_of_subset_of_nonneg
      (fun u hu => (mem_cappedActualAtoms M b u).mpr (exactRoots u hu))
      (fun u hu _ => capped_actual_atom_price_nonneg M b z price u hu)

/-- §§4,6: banks requiring different full exponents of the same base
cannot intersect. -/
theorem capped_actual_incompatible_banks (I : Finset ℕ) (p j k : ℕ)
    (different : j ≠ k) :
    Disjoint (I.filter (fun b => b.factorization p = j))
      (I.filter (fun b => b.factorization p = k)) := by
  apply disjoint_left.mpr
  intro b hb hc
  exact different ((mem_filter.mp hb).2.symm.trans (mem_filter.mp hc).2)

def cappedActualSmallAtoms (M U b : ℕ) : Finset (ℕ × ℕ) :=
  (cappedActualAtoms M b).filter (fun u => u.1 ≤ U)

def cappedActualExternalAtoms (M U b : ℕ) : Finset (ℕ × ℕ) :=
  (cappedActualAtoms M b).filter (fun u => U < u.1)

def cappedActualSignificantAtoms (M U b : ℕ) (κ : ℝ) (z : ℕ → ℝ) :
    Finset (ℕ × ℕ) :=
  (cappedActualExternalAtoms M U b).filter
    (fun u => κ < cappedActualAtomPrice z u)

/-- The small atoms have the same full exponents as the original witness. -/
theorem capped_actual_small_atoms (M U b : ℕ) (um : U ≤ M) :
    cappedActualSmallAtoms M U b = cappedActualAtoms U b := by
  ext u
  constructor
  · intro hu
    obtain ⟨raw,small⟩ := mem_filter.mp hu
    obtain ⟨pm,jp,eq⟩ := (mem_cappedActualAtoms M b u).mp raw
    have pu : u.1 ∈ primesTo U :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp pm).2⟩
    exact (mem_cappedActualAtoms U b u).mpr ⟨pu,jp,eq⟩
  · intro hu
    obtain ⟨pu,jp,eq⟩ := (mem_cappedActualAtoms U b u).mp hu
    have small := mem_range.mp (mem_filter.mp pu).1
    have pm : u.1 ∈ primesTo M :=
      mem_filter.mpr ⟨mem_range.mpr (by omega),(mem_filter.mp pu).2⟩
    exact mem_filter.mpr ⟨(mem_cappedActualAtoms M b u).mpr ⟨pm,jp,eq⟩,by omega⟩

/-- §§3,5,9: the small load on an exact h-profile is precisely s_h,
including all its small-prime powers. -/
theorem capped_actual_profile_small_load (M U b h : ℕ) (z : ℕ → ℝ)
    (um : U ≤ M) (bp : 0 < b) (hd : h ∣ b)
    (clean : ∀ p ∈ primesTo U, ¬p ∣ b/h) :
    (cappedActualSmallAtoms M U b).sum (cappedActualAtomPrice z) =
      cappedActualLoad U z h := by
  rw [capped_actual_small_atoms M U b um,capped_actual_atom_load]
  have hp := Nat.pos_of_dvd_of_pos hd bp
  have quotient : b/h ≠ 0 := by
    intro zero
    have eq := Nat.div_mul_cancel hd
    rw [zero,zero_mul] at eq
    exact bp.ne' eq.symm
  apply sum_congr rfl
  intro p pu
  have zero : (b/h).factorization p = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (clean p pu)
  have eq := Nat.factorization_mul quotient hp.ne'
  rw [Nat.div_mul_cancel hd] at eq
  rw [eq,Finsupp.add_apply,zero,zero_add]

theorem capped_actual_small_external_load (M U b : ℕ) (z : ℕ → ℝ) :
    cappedActualLoad M z b =
      (cappedActualSmallAtoms M U b).sum (cappedActualAtomPrice z)+
        (cappedActualExternalAtoms M U b).sum (cappedActualAtomPrice z) := by
  rw [← capped_actual_atom_load M b z,cappedActualSmallAtoms,
    cappedActualExternalAtoms,sum_filter,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro u hu
  by_cases small : u.1 ≤ U <;> simp [small,not_lt.mpr,lt_of_not_ge]

/-- §§7,9: the significant witness uses part of the actual capped
target hinge; all other target atoms retain their nonnegative price. -/
theorem capped_actual_significant_load_le (M U b : ℕ) (κ : ℝ) (z : ℕ → ℝ)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p) :
    let Y := (cappedActualSmallAtoms M U b).sum (cappedActualAtomPrice z)+
      (cappedActualSignificantAtoms M U b κ z).sum (cappedActualAtomPrice z)
    Y ≤ cappedActualLoad M z b ∧
      max (Y-1) 0 ≤ max (cappedActualLoad M z b-1) 0 := by
  intro Y
  have load : Y ≤ cappedActualLoad M z b := by
    rw [capped_actual_small_external_load M U b z]
    apply add_le_add_left
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun u hu _ => capped_actual_atom_price_nonneg M b z price u (mem_filter.mp hu).1)
  exact ⟨load,max_le_max (sub_le_sub_right load 1) le_rfl⟩

/-- §7: the insignificant source loss is bounded by the number of
external full atoms, without any square restriction. -/
theorem capped_actual_insignificant_loss (M U b : ℕ) (κ : ℝ) (z : ℕ → ℝ)
    (kn : 0 ≤ κ) :
    cappedActualLoad M z b -
      ((cappedActualSmallAtoms M U b).sum (cappedActualAtomPrice z) +
        (cappedActualSignificantAtoms M U b κ z).sum (cappedActualAtomPrice z)) ≤
      κ*((cappedActualExternalAtoms M U b).card:ℝ) := by
  classical
  let P := cappedActualAtoms M b
  let Q := cappedActualExternalAtoms M U b
  let S := cappedActualSignificantAtoms M U b κ z
  let w := cappedActualAtomPrice z
  have split : P.sum w = (cappedActualSmallAtoms M U b).sum w+Q.sum w := by
    change (cappedActualAtoms M b).sum (cappedActualAtomPrice z) =
      (cappedActualSmallAtoms M U b).sum (cappedActualAtomPrice z)+
        (cappedActualExternalAtoms M U b).sum (cappedActualAtomPrice z)
    rw [capped_actual_atom_load]
    exact capped_actual_small_external_load M U b z
  have sub : S ⊆ Q := filter_subset _ _
  have low : (Q\S).sum w ≤ κ*((Q\S).card:ℝ) := by
    calc
      _ ≤ ∑ _u ∈ Q\S, κ := by
        apply sum_le_sum
        intro u hu
        have h := mem_sdiff.mp hu
        exact le_of_not_gt (fun high => h.2 (mem_filter.mpr ⟨h.1,high⟩))
      _ = _ := by simp [mul_comm]
  have size : ((Q\S).card:ℝ) ≤ Q.card := Nat.cast_le.mpr (card_le_card sdiff_subset)
  have total := low.trans (mul_le_mul_of_nonneg_left size kn)
  have rest : (Q\S).sum w+S.sum w=Q.sum w := sum_sdiff sub
  rw [← capped_actual_atom_load M b z]
  change P.sum w-((cappedActualSmallAtoms M U b).sum w+S.sum w) ≤ _
  linarith only [split,rest,total]

/-- §9: every higher full power has its square marker; first powers use
their base marker. -/
def cappedActualMarker (u : ℕ × ℕ) : ℕ :=
  if u.2=1 then u.1 else u.1^2

theorem capped_actual_marker_spec (M b : ℕ) (u : ℕ × ℕ)
    (bp : 0 < b) (hu : u ∈ cappedActualAtoms M b) :
    cappedActualMarker u ∣ b ∧
      cappedActualMarker u ≤ cappedActualAtomValue u := by
  obtain ⟨pm,jp,eq⟩ := (mem_cappedActualAtoms M b u).mp hu
  have pp := (mem_filter.mp pm).2
  have power : cappedActualAtomValue u ∣ b := by
    exact (pp.pow_dvd_iff_le_factorization bp.ne').mpr eq.ge
  by_cases first : u.2=1
  · simpa [cappedActualMarker,cappedActualAtomValue,first] using
      (show cappedActualAtomValue u ∣ b ∧
        cappedActualAtomValue u ≤ cappedActualAtomValue u from ⟨power,le_rfl⟩)
  · have two : 2 ≤ u.2 := by omega
    have marker : u.1^2 ∣ b :=
      (pp.pow_dvd_iff_le_factorization bp.ne').mpr (two.trans_eq eq.symm)
    exact ⟨by simpa [cappedActualMarker,first] using marker,
      by simpa [cappedActualMarker,first,cappedActualAtomValue] using
        (Nat.pow_le_pow_right pp.pos two)⟩

/-- §9 bank verification: banning first-rare base markers and all square
markers up to the cutoff forbids every actual rare atom up to it.
Specified bases are omitted, as required in the written bank proof. -/
theorem capped_actual_marker_excludes_rare (M b K : ℕ) (E D : Finset ℕ)
    (bp : 0 < b)
    (banFirst : ∀ p ∈ E, p ∉ D → p ≤ K → ¬p ∣ b)
    (banSquare : ∀ p ∈ primesTo M, p ∉ D → p^2 ≤ K → ¬p^2 ∣ b) :
    ∀ u ∈ cappedActualAtoms M b, u.1 ∉ D →
      (u.1 ∈ E ∨ u.2 ≠ 1) → K < cappedActualAtomValue u := by
  intro u hu outside rare
  apply lt_of_not_ge
  intro small
  have spec := capped_actual_marker_spec M b u bp hu
  by_cases first : u.2=1
  · have inE : u.1 ∈ E := rare.resolve_right (not_not.mpr first)
    have marker : u.1 ≤ K := by
      simpa [cappedActualMarker,first] using spec.2.trans small
    exact banFirst u.1 inE outside marker
      (by simpa [cappedActualMarker,first] using spec.1)
  · exact banSquare u.1 ((mem_cappedActualAtoms M b u).mp hu).1 outside
      (by simpa [cappedActualMarker,first] using spec.2.trans small)
      (by simpa [cappedActualMarker,first] using spec.1)

/-- §9, large-rare resource: the actual full-atom charges fit the hinge
increment after deleting those atoms, even for unbounded target powers. -/
theorem capped_actual_large_rare_resource (M U b : ℕ) (κ T : ℝ)
    (z : ℕ → ℝ) (E : Finset ℕ)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p) :
    let S := cappedActualSignificantAtoms M U b κ z
    let B := S.filter (fun u => (u.1 ∈ E ∨ u.2 ≠ 1) ∧
      T < (cappedActualAtomValue u:ℝ))
    let c := (cappedActualSmallAtoms M U b).sum (cappedActualAtomPrice z)
    let Y := c+S.sum (cappedActualAtomPrice z)
    let Y₀ := c+(S\B).sum (cappedActualAtomPrice z)
    c ≤ 1 →
    (∑ u ∈ B, max (c+cappedActualAtomPrice z u-1) 0) ≤
      max (Y-1) 0-max (Y₀-1) 0 := by
  classical
  intro S B c Y Y₀ cu
  have sn : ∀ u ∈ S, 0 ≤ cappedActualAtomPrice z u := by
    intro u hu
    exact capped_actual_atom_price_nonneg M b z price u
      (mem_filter.mp (mem_filter.mp hu).1).1
  have cn : 0 ≤ c := sum_nonneg (fun u hu =>
    capped_actual_atom_price_nonneg M b z price u (mem_filter.mp hu).1)
  have sub : B ⊆ S := filter_subset _ _
  have split : (S\B).sum (cappedActualAtomPrice z)+B.sum (cappedActualAtomPrice z) =
      S.sum (cappedActualAtomPrice z) := sum_sdiff sub
  have base : c ≤ Y₀ := le_add_of_nonneg_right
    (sum_nonneg (fun u hu => sn u (mem_sdiff.mp hu).1))
  have pay := rare_increment_payment B (cappedActualAtomPrice z) c Y₀
    (B.sum (cappedActualAtomPrice z)) cn cu base (fun u hu => sn u (sub hu)) le_rfl
  have eq : Y₀+B.sum (cappedActualAtomPrice z) = Y := by
    dsimp only [Y₀,Y]
    linarith only [split]
  rw [eq] at pay
  have chargeEq : (∑ u ∈ B, max (c+cappedActualAtomPrice z u-1) 0) =
      ∑ u ∈ B, max (cappedActualAtomPrice z u-(1-c)) 0 := by
    apply sum_congr rfl
    intro u hu
    congr 1 <;> ring
  rw [chargeEq]
  exact pay

/-- §9, last class: all exact regular roots share the one residual
hinge, both without a rare atom and with a specified small rare atom.
The latter is one actual full atom, even when its exponent exceeds one. -/
theorem capped_actual_unsaturated_resource (M U b : ℕ) (κ T : ℝ)
    (z : ℕ → ℝ) (E : Finset ℕ)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p) :
    let S := cappedActualSignificantAtoms M U b κ z
    let B := S.filter (fun u => (u.1 ∈ E ∨ u.2 ≠ 1) ∧
      T < (cappedActualAtomValue u:ℝ))
    let R := S.filter (fun u => u.1 ∉ E ∧ u.2=1)
    let c := (cappedActualSmallAtoms M U b).sum (cappedActualAtomPrice z)
    let Y₀ := c+(S\B).sum (cappedActualAtomPrice z)
    (c ≤ 1 → (∑ u ∈ R, max (c+cappedActualAtomPrice z u-1) 0) ≤
      max (Y₀-1) 0) ∧
    (∀ e ∈ S\B, (e.1 ∈ E ∨ e.2 ≠ 1) →
      let c' := c+cappedActualAtomPrice z e
      c' ≤ 1 → (∑ u ∈ R, max (c'+cappedActualAtomPrice z u-1) 0) ≤
        max (Y₀-1) 0) := by
  classical
  intro S B R c Y₀
  let w := cappedActualAtomPrice z
  have sn : ∀ u ∈ S, 0 ≤ w u := by
    intro u hu
    exact capped_actual_atom_price_nonneg M b z price u
      (mem_filter.mp (mem_filter.mp hu).1).1
  have regular : R ⊆ S\B := by
    intro u hu
    obtain ⟨us,ue,uj⟩ := mem_filter.mp hu
    refine mem_sdiff.mpr ⟨us,?_⟩
    intro ub
    have rare := (mem_filter.mp ub).2.1
    exact rare.elim ue (fun ne => ne uj)
  have charge (d : ℝ) (du : d ≤ 1) (load : d+R.sum w ≤ Y₀) :
      (∑ u ∈ R, max (d+w u-1) 0) ≤ max (Y₀-1) 0 := by
    have paid := rare_hinge_sum R w (1-d) (by linarith)
      (fun u hu => sn u (mem_sdiff.mp (regular hu)).1)
    have eq : (∑ u ∈ R, max (d+w u-1) 0) =
        ∑ u ∈ R, max (w u-(1-d)) 0 := by
      apply sum_congr rfl
      intro u hu
      congr 1 <;> ring
    rw [eq]
    exact paid.trans (max_le_max (by linarith only [load]) le_rfl)
  constructor
  · intro cu
    apply charge c cu
    exact add_le_add_left (sum_le_sum_of_subset_of_nonneg regular
      (fun u hu _ => sn u (mem_sdiff.mp hu).1)) c
  · intro e he rare c' cu
    apply charge c' cu
    have fresh : e ∉ R := by
      intro er
      have reg := (mem_filter.mp er).2
      exact rare.elim reg.1 (fun ne => ne reg.2)
    have sub : insert e R ⊆ S\B := insert_subset he regular
    have total := sum_le_sum_of_subset_of_nonneg (f := w) sub
      (fun u hu _ => sn u (mem_sdiff.mp hu).1)
    rw [sum_insert fresh] at total
    change c+w e+R.sum w ≤ c+(S\B).sum w
    linarith only [total]

end
end Erdos708
