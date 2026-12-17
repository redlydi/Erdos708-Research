import Erdos708.CertificateBounds

namespace Erdos708
open Finset

-- Bit i is the (i+1)-st label. All costs are scaled by 26.
def linkCost (m : ℕ) : ℕ :=
  7*(m%2) + 6*(m/2%2) + 13*(m/4%2) + 10*(m/8%2) + 15*(m/16%2) + 7*(m/32%2)

def linkRank (m : ℕ) : ℕ :=
  m%2 + m/2%2 + m/4%2 + m/8%2 + m/16%2 + m/32%2

private def src : Finset ℕ := {5,6,11,12,17,18,24,35,36,41,42,48}
private def dst : Finset ℕ := {0,3,9,10,21,22,28,33,34,40,43,52}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem moments :
    ∀ d : Fin 64, linkCost d ≤ 26 →
      (src.filter (fun b => (d.val &&& b) = d.val)).card =
      (dst.filter (fun b => (d.val &&& b) = d.val)).card := by
  decide +kernel

/-- Moment projection §4. Any polynomial on the 27 feasible masks, even
with a constant term, fails the local binary slack sandwich. -/
theorem binary_link_obstruction :
    ¬ ∃ a : ℕ → ℝ,
      let H := fun b : ℕ => ∑ d ∈ (range 64).filter (fun d => linkCost d ≤ 26),
        if (d &&& b) = d then a d else 0
      (∀ b : ℕ, b < 64 → linkCost b ≤ 26 → 2 ≤ linkRank b → 1 ≤ H b) ∧
      (∀ b : ℕ, b < 64 → H b ≤ if b = 0 then 0 else 1) := by
  rintro ⟨a,h⟩
  let K := (range 64).filter fun d => linkCost d ≤ 26
  let H := fun b : ℕ => ∑ d ∈ K, if (d &&& b) = d then a d else 0
  have eq : src.sum H = dst.sum H := by
    unfold H
    rw [sum_comm,sum_comm (s := dst)]
    refine sum_congr rfl fun d hd => ?_
    obtain ⟨e,g⟩ := mem_filter.mp hd
    have x := moments ⟨d,mem_range.mp e⟩ g
    rw [← sum_filter,← sum_filter,sum_const,sum_const]
    exact congrArg (fun k : ℕ => k • a d) x
  have good : ∀ b ∈ src, b < 64 ∧ linkCost b ≤ 26 ∧ 2 ≤ linkRank b := by decide +kernel
  have valid : ∀ b ∈ dst, b < 64 := by decide +kernel
  have l : (∑ _b ∈ src, (1:ℝ)) ≤ src.sum H := by
    refine sum_le_sum fun b hb => ?_
    exact h.1 b (good b hb).1 (good b hb).2.1 (good b hb).2.2
  have u : dst.sum H ≤ ∑ b ∈ dst, if b = 0 then (0:ℝ) else 1 :=
    sum_le_sum fun b hb => h.2 b (valid b hb)
  have lt := l.trans (eq.le.trans u)
  have a1 : src.card = 12 := by decide +kernel
  have a2 : (dst.filter (fun b => b ≠ 0)).card = 11 := by decide +kernel
  rw [sum_const] at lt
  have y : (∑ b ∈ dst, if b = 0 then (0:ℝ) else 1) =
      ∑ _ ∈ dst.filter (fun b => b ≠ 0), (1:ℝ) := by
    rw [sum_filter]
    simp [ite_not]
  rw [y,sum_const,a1,a2] at lt
  norm_num at lt


-- Section 4: costs (8,9,8,19,13)/47, in least-significant-bit order.
def fiveLinkCost (m : ℕ) : ℕ :=
  8*(m%2) + 9*(m/2%2) + 8*(m/4%2) + 19*(m/8%2) + 13*(m/16%2)

def fiveLinkRank (m : ℕ) : ℕ :=
  m%2 + m/2%2 + m/4%2 + m/8%2 + m/16%2

def fiveLinkFaces (q : Fin 5) : Finset ℕ :=
  (range 32).filter fun m =>
    (m &&& 2^q.val) = 0 ∧ fiveLinkCost m + fiveLinkCost (2^q.val) ≤ 47

def fiveLinkFacets (q : Fin 5) : Finset ℕ :=
  (fiveLinkFaces q).filter fun m =>
    ∀ e : Fin 32, e.val ∈ fiveLinkFaces q → (m &&& e.val) = m → e.val = m

def fiveLinkExpectedFacets (q : Fin 5) : Finset ℕ :=
  if q.val = 0 then {24,14,22}
  else if q.val = 1 then {24,13,21}
  else if q.val = 2 then {24,11,19}
  else if q.val = 3 then {17,18,20,7}
  else {9,10,12,7}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
/-- Every possible last label has the listed facets, rank three, and no
common facet vertex. The counts 13 or 12 exclude a uniform rank-three link. -/
theorem five_label_order_obstruction :
    ∀ q : Fin 5,
      (fiveLinkFaces q).card = (if q.val < 3 then 13 else 12) ∧
      fiveLinkFacets q = fiveLinkExpectedFacets q ∧
      (∀ m : Fin 32, m.val ∈ fiveLinkFaces q → fiveLinkRank m ≤ 3) ∧
      (∃ m : Fin 32, m.val ∈ fiveLinkFaces q ∧ fiveLinkRank m = 3) ∧
      (∀ i : Fin 5, ∃ m : Fin 32, m.val ∈ fiveLinkFacets q ∧
        (m.val &&& 2^i.val) = 0) := by
  decide +kernel

-- The report scales the prescribed values by five.
def topOnlyScaled (D : Finset ℕ) : ℕ :=
  min D.card (if D.card = 8 then 10 else 5)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
private theorem top_only_powerset_sum :
    (∑ D ∈ (range 9).powerset.erase (range 9),
      (-1 : ℤ)^(9-D.card) * (topOnlyScaled D : ℤ)) = 3 := by
  decide +kernel

/-- The rank-eight top-only prescription on nine labels has value -3/5
on the full mask. This is the identical assertion after multiplying all
values and coefficients by five. The forbidden full coefficient is zero. -/
theorem rank_eight_top_only_obstruction (a : Finset ℕ → ℝ)
    (hzero : a (range 9) = 0)
    (hface : ∀ D ⊆ range 9, D.card ≤ 8 →
      booleanValue a D = (topOnlyScaled D : ℝ)) :
    booleanValue a (range 9) = -3 := by
  have inv := certificate_inversion a (range 9)
  unfold maskDelta at inv
  rw [← add_sum_erase _ _ (mem_powerset_self (range 9)), hzero] at inv
  simp only [card_range, Nat.sub_self, pow_zero, one_mul] at inv
  have hsum :
      (∑ D ∈ (range 9).powerset.erase (range 9),
        (-1 : ℝ)^(9-D.card)*booleanValue a D) =
      ∑ D ∈ (range 9).powerset.erase (range 9),
        (-1 : ℝ)^(9-D.card)*(topOnlyScaled D : ℝ) := by
    apply sum_congr rfl
    intro D hD
    have sub := mem_powerset.mp (mem_erase.mp hD).2
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨sub,(mem_erase.mp hD).1⟩)
    simp only [card_range] at lt
    rw [hface D sub (by omega)]
  have calcSum :
      (∑ D ∈ (range 9).powerset.erase (range 9),
        (-1 : ℝ)^(9-D.card)*(topOnlyScaled D : ℝ)) = 3 := by
    have h := congrArg (fun z : ℤ => (z : ℝ)) top_only_powerset_sum
    push_cast at h
    exact h
  rw [hsum,calcSum] at inv
  linarith

end Erdos708
