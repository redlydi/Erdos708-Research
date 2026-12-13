import Erdos708.Interpolation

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

end Erdos708
