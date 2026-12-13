import Erdos708.Interpolation

namespace Erdos708
open Finset

-- Integer masses (denominator 30), costs (denominator 19), and prices
-- (denominator 10) from the seven-label marginal-threshold witness.
private def sevenCost (b : ℕ) : ℕ :=
  4*(b%2)+4*(b/2%2)+9*(b/4%2)+9*(b/8%2)+3*(b/16%2)+4*(b/32%2)+12*(b/64%2)
private def sevenPrice (b : ℕ) : ℕ :=
  10*(b%2)+6*(b/2%2)+8*(b/4%2)+10*(b/8%2)+7*(b/16%2)+7*(b/32%2)+10*(b/64%2)
private def sevenSource : Finset (ℕ × ℕ) :=
  {(7,1),(11,1),(12,3),(21,1),(22,1),(25,1),(26,1),(37,1),(38,1),(41,1),
    (42,1),(51,2),(52,1),(56,1),(65,2),(66,4),(80,4),(96,3)}
private def sevenTarget : Finset (ℕ × ℕ) :=
  {(0,3),(3,2),(17,2),(18,2),(33,2),(34,2),(48,2),(55,1),(59,1),(70,2),
    (74,2),(77,2),(84,2),(88,2),(100,1),(104,1),(108,1)}
private def sevenMoment (S : Finset (ℕ × ℕ)) (d : ℕ) : ℕ :=
  (S.filter (fun b => (b.1 &&& d) = d)).sum Prod.snd
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

theorem seven_label_threshold_obstruction :
    (∀ b ∈ sevenSource, b.1 < 128 ∧ sevenCost b.1 ≤ 19) ∧
    (∀ b ∈ sevenTarget, b.1 < 128) ∧
    ((range 128).filter (fun d => sevenCost d ≤ 19)).card = 47 ∧
    sevenSource.sum Prod.snd = 30 ∧ sevenTarget.sum Prod.snd = 30 ∧
    (∀ d : Fin 128, sevenCost d ≤ 19 → sevenMoment sevenSource d = sevenMoment sevenTarget d) ∧
    (sevenSource.filter (fun b => 14 < sevenPrice b.1)).sum Prod.snd = 30 ∧
    (sevenTarget.filter (fun b => 4 < sevenPrice b.1)).sum Prod.snd = 27 ∧
    (∑ b ∈ sevenSource, b.2*(sevenPrice b.1-20)) = 68 ∧
    (∑ b ∈ sevenTarget, b.2*(sevenPrice b.1-10)) = 355 := by
  decide +kernel

theorem cap_fourth_difference_obstruction :
    (∑ j ∈ range 5, (-1:ℤ)^(4-j) * (Nat.choose 4 j : ℤ) * (min j 2 : ℤ)) = 2 ∧
    (∑ j ∈ range 5, (-1:ℤ)^(4-j) * (Nat.choose 4 j : ℤ) * (min (j+1) 2 : ℤ)) = -1 := by
  decide +kernel

-- Four equal costs 3/10, equal prices 4/5 and reciprocal mass 1/10.
-- Source and independent laws in units of 1/10000.
private def convexRank (b : ℕ) : ℕ := b%2+b/2%2+b/4%2+b/8%2
private def convexSource (b : ℕ) : ℕ :=
  if convexRank b = 0 then 6560 else if convexRank b = 1 then 730
  else if convexRank b = 2 then 80 else if convexRank b = 3 then 10 else 0
private def convexIndependent (b : ℕ) : ℕ := 9^(4-convexRank b)

theorem independent_convex_order_obstruction :
    (∀ b : Fin 16, 0 < convexSource b → convexRank b ≤ 3) ∧
    (∑ b ∈ range 16, convexSource b) = 10000 ∧
    (∑ b ∈ range 16, convexIndependent b) = 10000 ∧
    (∀ d : Fin 16, convexRank d ≤ 3 →
      (∑ b ∈ (range 16).filter (fun b => (b &&& d.val) = d.val), convexSource b) =
      (∑ b ∈ (range 16).filter (fun b => (b &&& d.val) = d.val), convexIndependent b)) ∧
    (∑ b ∈ range 16, convexSource b * (4*convexRank b-10)) = 80 ∧
    (∑ b ∈ range 16, convexIndependent b * (4*convexRank b-10)) = 78 := by
  decide +kernel

end Erdos708
