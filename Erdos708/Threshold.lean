import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Erdos708

/-- Equation (5), the pathwise step of the joint-threshold coupling.
No independence between the common, extra and terminal loads is required. -/
theorem threshold_reserve (common extra terminal d : ℝ)
    (extra_nonneg : 0 ≤ extra) (terminal_le : terminal ≤ 1) :
    max (common + extra - d) 0 - max (common + terminal - d - 1) 0 =
      min (max (common + extra - d) 0) (1 + extra - terminal) ∧
    0 ≤ max (common + extra - d) 0 - max (common + terminal - d - 1) 0 := by
  simp only [max_def, min_def]
  split_ifs <;> constructor <;> linarith

end Erdos708
