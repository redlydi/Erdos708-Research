import Erdos708.FiniteSignedTransfer

namespace Erdos708
open Finset

noncomputable section
variable {ι : Type*}

theorem signed_band_moment_reserve_unconditional (S : Finset ι) (p V D : ι → ℝ)
    (pos : ∀ i ∈ S, 0 ≤ p i) (dp : ∀ i ∈ S, 0 ≤ D i)
    (vp : ∀ i ∈ S, 0 ≤ V i) :
    let A := ∑ i ∈ S, p i*D i
    let B := ∑ i ∈ S, p i*D i*V i
    let C := ∑ i ∈ S, p i*(D i)^2
    (max (A-B) 0)^2/C ≤ ∑ i ∈ S, p i*(if 0 < D i then max (1-V i) 0 else 0) := by
  let h := fun i => p i*max (1-V i) 0
  let f := fun i => D i*Real.sqrt (h i)
  let g := fun i => if 0 < D i then Real.sqrt (h i) else 0
  have hp (i : ι) (hi : i ∈ S) : 0 ≤ h i :=
    mul_nonneg (pos i hi) (le_max_right _ _)
  have first : (∑ i ∈ S, f i*g i) =
      ∑ i ∈ S, p i*D i*max (1-V i) 0 := by
    apply sum_congr rfl
    intro i hi
    by_cases d : 0 < D i
    · simp only [f,g,if_pos d]
      calc
        _ = D i*(Real.sqrt (h i))^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hp i hi)]; dsimp [h]; ring
    · have z : D i = 0 := le_antisymm (le_of_not_gt d) (dp i hi)
      simp [f,g,z]
  have second : (∑ i ∈ S, (f i)^2) =
      ∑ i ∈ S, p i*(D i)^2*max (1-V i) 0 := by
    apply sum_congr rfl
    intro i hi
    dsimp [f]
    rw [mul_pow,Real.sq_sqrt (hp i hi)]
    dsimp [h]
    ring
  have third : (∑ i ∈ S, (g i)^2) =
      ∑ i ∈ S, p i*(if 0 < D i then max (1-V i) 0 else 0) := by
    apply sum_congr rfl
    intro i hi
    by_cases d : 0 < D i
    · simp only [g,if_pos d,Real.sq_sqrt (hp i hi),h]
    · simp [g,d]
  have cs := sum_mul_sq_le_sq_mul_sq S f g
  rw [first,second,third] at cs
  exact signed_band_moment_reserve S p V D pos dp vp cs

end

end Erdos708
