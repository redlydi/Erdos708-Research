import Erdos708.ThresholdObstructions
import Mathlib.Data.Rat.Defs

namespace Erdos708

-- The seven-label witness in §6. Bit i represents label i+1.
private def xoLabels (b : ℕ) : List ℕ :=
  (List.range 7).filter (fun i => b.testBit i)
private def xoCost (i : ℕ) : ℕ := [2,3,4,5,7,9,10][i]!
private def xoWeight (i : ℕ) : ℚ := ([3,6,5,5,5,7,6][i]! : ℚ)/8
private def xoSub (b : ℕ) : List ℕ :=
  (List.range 128).filter (fun d => d &&& b = d)
private def xoMaskCost (b : ℕ) : ℕ := ((xoLabels b).map xoCost).sum
private def xoCoefficient (b : ℕ) : ℚ :=
  let l := (xoLabels b).reverse
  if l.isEmpty then 0 else
    if (List.range l.length).all (fun j =>
      j%2=0 || (((l.take (j+1)).map xoCost).sum + xoCost l[j]!) ≤ 20)
    then (-1:ℚ)^(l.length-1) else 0
private def xoAverage (b : ℕ) (w : ℕ → ℚ) : ℚ :=
  ((xoSub b).map (fun d => xoCoefficient d * ((xoLabels d).map w).prod)).sum
private def xoG (b : ℕ) : ℚ :=
  ((xoLabels b).map xoWeight).sum - xoAverage b xoWeight -
    xoAverage b (fun i => 2*xoWeight i*(1-xoWeight i))/2
private def xoClippedCoeff (d : ℕ) : ℚ :=
  ((xoSub d).map (fun e =>
    (-1:ℚ)^((xoLabels d).length-(xoLabels e).length) * max 0 (xoG e))).sum
private def xoClipped (b : ℕ) : ℚ :=
  (((xoSub b).filter (fun d => xoMaskCost d ≤ 20)).map xoClippedCoeff).sum
private def xoSelect (b phase : ℕ) (rev : Bool) : ℕ :=
  let l := if rev then (xoLabels b).reverse else xoLabels b
  (l.foldl (fun (s : ℕ × ℕ) i =>
    let v := ([3,6,5,5,5,7,6] : List ℕ)[i]!
    (s.1+v, if (s.1+v)/8 > s.1/8 then s.2+2^i else s.2)) (phase,0)).2
private def xoSystematic (b : ℕ) (rev : Bool) : ℚ :=
  ((List.range 8).map (fun t =>
    ((xoSub (xoSelect b t rev)).map xoCoefficient).sum)).sum / 8
private def xoSystematicCoeff (d : ℕ) (rev : Bool) : ℚ :=
  ((xoSub d).map (fun e =>
    (-1:ℚ)^((xoLabels d).length-(xoLabels e).length) * xoSystematic e rev)).sum
set_option maxRecDepth 30000
set_option maxHeartbeats 16000000

theorem xor_clipping_obstruction :
    xoMaskCost 46 = 21 ∧
    ((xoLabels 46).map xoWeight).sum = 23/8 ∧
    xoG 46 = 77525/65536 ∧
    xoClipped 46 = 127701/65536 ∧
    xoG 46 ≤ 15/8 ∧
    15/8 < xoClipped 46 ∧
    xoClipped 46 - 15/8 = 4821/65536 := by
  decide +kernel

theorem systematic_rounding_obstruction :
    xoMaskCost 46 > 20 ∧
    xoSystematicCoeff 46 false = 1/8 ∧
    xoSystematicCoeff 46 true = 1/8 := by
  decide +kernel

end Erdos708
