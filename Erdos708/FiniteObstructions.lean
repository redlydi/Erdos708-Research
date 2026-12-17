import Erdos708.LinkObstruction
import Mathlib.Tactic.Ring

namespace Erdos708
open Finset

-- Four labels, binary masks; weights and masses are exactly those in §6.
private def fourSource : List ℕ := [13,15,0,0]
private def fourTarget : List ℕ := [2,5,9,12]
private def fourRank (b : ℕ) : ℕ :=
  b%2 + b/2%2 + b/4%2 + b/8%2
private def fourPrice (b : ℕ) : ℕ :=
  10*(b%2) + 15*(b/2%2) + 8*(b/4%2) + 8*(b/8%2)

theorem unrooted_binary_obstruction :
    (∀ i : Fin 4,
      (fourSource.filter (fun b => (b &&& 2^i.val) ≠ 0)).length =
      (fourTarget.filter (fun b => (b &&& 2^i.val) ≠ 0)).length) ∧
    (∀ s : Fin 16,
      (fourTarget.map (fun b => min (fourRank (b &&& s.val)) 1)).sum ≤
      (fourSource.map (fun b => min (fourRank (b &&& s.val)) 2)).sum) ∧
    (fourSource.map (fun b => min (fourPrice b) 40)).sum = 66 ∧
    (fourTarget.map (fun b => min (fourPrice b) 20)).sum = 67 := by
  decide +kernel

-- Five unit-price labels, followed by the fractional label f.
-- Costs scaled by 17, prices by 4, measures by 10.
private def diagonalRank (b : ℕ) : ℕ :=
  b%2 + b/2%2 + b/4%2 + b/8%2 + b/16%2
private def diagonalCost (b : ℕ) : ℕ :=
  6*diagonalRank b + 4*(b/32%2)
private def diagonalPrice (b : ℕ) : ℕ :=
  4*diagonalRank b + b/32%2
private def diagonalSource (b : ℕ) : ℕ :=
  if b = 32 then 6 else if b/32%2 = 1 ∧ diagonalRank b = 2 then 1 else 0
private def diagonalTarget (b : ℕ) : ℕ :=
  if b = 63 then 1 else if b/32%2 = 1 ∧ diagonalRank b = 1 then 3 else 0
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

theorem diagonal_target_obstruction :
    (∀ b : Fin 64, 0 < diagonalSource b → diagonalCost b ≤ 17) ∧
    (∀ d : Fin 64, diagonalCost d ≤ 17 →
      (∑ b ∈ (range 64).filter (fun b => (d.val &&& b) = d.val), diagonalSource b) =
      (∑ b ∈ (range 64).filter (fun b => (d.val &&& b) = d.val), diagonalTarget b)) ∧
    (∑ b ∈ range 64, diagonalSource b * (diagonalPrice b - 8)) = 10 ∧
    (∑ b ∈ range 64, diagonalTarget b * (diagonalPrice b - 4)) = 32 ∧
    (∑ b ∈ range 64, diagonalSource b * (diagonalPrice b - 4)) = 50 := by
  decide +kernel

theorem pair_correction_not_exact :
    (5:ℝ)/2 - 31/32 - 10*(1/4) = -31/32 ∧
    (5:ℝ)/2 - 31/32 - 10*(1/4) < max ((5:ℝ)/2-2) 0 := by
  norm_num

theorem deletion_target_obstruction :
    (3:ℝ)/25 * (Nat.choose 20 2 : ℝ) > max ((4:ℝ)/5*20-1) 0 := by
  norm_num [Nat.choose]

theorem mixed_band_reserve_margin :
    (1/27:ℝ)^2*(1-1/26)/4-(1/12)^3/24 = 1483/4852224 ∧
    0 < (1/27:ℝ)^2*(1-1/26)/4-(1/12)^3/24 := by
  norm_num

end Erdos708
