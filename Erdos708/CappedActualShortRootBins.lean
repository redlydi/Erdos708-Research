import Erdos708.CappedActualShortRootGeometry
import Erdos708.CappedActualBoundaryBand
import Erdos708.CappedActualShortBanks

namespace Erdos708
open Finset Real

/-- Aggregate one dyadic bin of the actual short common-root row. -/
theorem capped_short_common_root_dyadic_sum
    (P : Finset (ℕ×ℕ)) (F : Finset (Finset (ℕ×ℕ))) (N C : ℝ)
    (q u U i Z : ℕ) (np : 0 < N) (cn : 0 ≤ C)
    (qp : 0 < q) (up : 0 < u) (Up : 0 < U) (zz : 1 < Z)
    (u2 : (q:ℝ)*(u:ℝ)^2 ≤ N)
    (exterior : ∀ p : ℕ, p.Prime → p∣u → U<p)
    (prime : ∀ m ∈ P, m.1.Prime ∧ 0 < m.2)
    (data : ∀ D ∈ F, D ⊆ P ∧ ∃ m ∈ D, Z ≤ cappedActualAtomValue m)
    (vpos : ∀ D ∈ F, 0 < D.prod cappedActualAtomValue)
    (v2 : ∀ D ∈ F, (q:ℝ)*((D.prod cappedActualAtomValue:ℕ):ℝ)^2 ≤ N)
    (short : ∀ D ∈ F, N/((q:ℝ)*(u.lcm (D.prod cappedActualAtomValue):ℕ)) < U)
    (lo : ∀ D ∈ F, (2:ℝ)^i ≤ N/((q:ℝ)*(u.lcm (D.prod cappedActualAtomValue):ℕ)))
    (hi : ∀ D ∈ F, N/((q:ℝ)*(u.lcm (D.prod cappedActualAtomValue):ℕ)) < (2:ℝ)^(i+1))
    (I : Finset (ℕ×ℕ) → ℝ)
    (upper : ∀ D ∈ F, I D ≤ C*(N/((q:ℝ)*(u.lcm (D.prod cappedActualAtomValue):ℕ)))/(1+(i:ℝ))) :
    let K := 6+2*log 4+16/log 2
    let μ := ∑ m ∈ P, (1:ℝ)/(cappedActualAtomValue m:ℕ)
    (∑ D ∈ F,I D) ≤ (C*(N/((q:ℝ)*u))/(1+(i:ℝ)))*((2*K/log Z)*exp μ) := by
  intro K μ
  let X := N/((q:ℝ)*(u:ℝ)*2^(i+1))
  have Qp : (0:ℝ) < q := Nat.cast_pos.mpr qp
  have Up' : (0:ℝ) < u := Nat.cast_pos.mpr up
  have xp : 0 < X := by dsimp [X]; positivity
  have cop (D : Finset (ℕ×ℕ)) (hd : D ∈ F) : u.Coprime (D.prod cappedActualAtomValue) :=
    capped_short_common_root_coprime N q u _ U qp up (vpos D hd) u2 (v2 D hd)
      exterior (short D hd)
  have band := capped_actual_dyadic_marked_atom_mass P F Z X zz xp prime (by
    intro D hd
    have H := capped_short_common_root_complement_band N q u _ U i np qp up
      (vpos D hd) Up u2 (cop D hd) (short D hd) (lo D hd) (hi D hd)
    exact ⟨(data D hd).1,H.2.1.le,H.2.2,(data D hd).2⟩)
  let W := C*(N/((q:ℝ)*u))/(1+(i:ℝ))
  have wn : 0 ≤ W := by dsimp [W]; positivity
  have pt (D : Finset (ℕ×ℕ)) (hd : D ∈ F) :
      I D ≤ W*(1/((D.prod cappedActualAtomValue:ℕ):ℝ)) := by
    have H := upper D hd
    rw [(cop D hd).lcm_eq_mul,Nat.cast_mul] at H
    refine H.trans_eq ?_
    dsimp [W]
    have Vp : (0:ℝ) < (D.prod cappedActualAtomValue:ℕ) := Nat.cast_pos.mpr (vpos D hd)
    field_simp [Qp.ne',Up'.ne',Vp.ne',show 1+(i:ℝ) ≠ 0 by positivity]; ring
  calc
    _ ≤ ∑ D ∈ F, W*(1/((D.prod cappedActualAtomValue:ℕ):ℝ)) := sum_le_sum pt
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left band wn

/-- Sum all short common-root intersections, including the bottom quotient
scale at one, whose coarse cost is included in the unit harmonic term. -/
theorem capped_short_common_root_all_bins
    (P : Finset (ℕ×ℕ)) (F : Finset (Finset (ℕ×ℕ))) (N C : ℝ)
    (q u U Z : ℕ) (np : 0 < N) (cn : 0 ≤ C)
    (qp : 0 < q) (up : 0 < u) (Up : 0 < U) (zz : 1 < Z)
    (u2 : (q:ℝ)*(u:ℝ)^2 ≤ N)
    (exterior : ∀ p : ℕ, p.Prime → p∣u → U<p)
    (prime : ∀ m ∈ P, m.1.Prime ∧ 0 < m.2)
    (data : ∀ D ∈ F, D ⊆ P ∧ ∃ m ∈ D, Z ≤ cappedActualAtomValue m)
    (vpos : ∀ D ∈ F, 0 < D.prod cappedActualAtomValue)
    (v2 : ∀ D ∈ F, (q:ℝ)*((D.prod cappedActualAtomValue:ℕ):ℝ)^2 ≤ N) :
    let H := fun D : Finset (ℕ×ℕ) => N/((q:ℝ)*(u.lcm (D.prod cappedActualAtomValue):ℕ))
    (∀ D ∈ F, 1 ≤ H D ∧ H D < U) →
    ∀ I : Finset (ℕ×ℕ) → ℝ,
      (∀ D ∈ F, I D ≤ C*H D/(1+(Nat.log 2 ⌊H D⌋₊:ℝ))) →
    let K := 6+2*log 4+16/log 2
    let μ := ∑ m ∈ P, (1:ℝ)/(cappedActualAtomValue m:ℕ)
    (∑ D ∈ F,I D) ≤ (C*(N/((q:ℝ)*u)))*((2*K/log Z)*exp μ)*
      (1+log ((Nat.log 2 U:ℝ)+1)) := by
  classical
  intro H lengths I upper K μ
  let ix (D : Finset (ℕ×ℕ)) := Nat.log 2 ⌊H D⌋₊
  let J := Nat.log 2 U+1
  let A := (C*(N/((q:ℝ)*u)))*((2*K/log Z)*exp μ)
  have ap : 0 ≤ A := by
    have zp : 0 < log (Z:ℝ) := log_pos (by exact_mod_cast zz)
    have l4 := log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    have l2 := log_pos (by norm_num : (1:ℝ) < 2)
    dsimp [A,K]
    positivity
  have maps : ∀ D ∈ F, ix D ∈ range J := by
    intro D hd
    have fU : ⌊H D⌋₊ ≤ U :=
      Nat.floor_le_floor ((lengths D hd).2.le) |>.trans_eq (Nat.floor_natCast U)
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right fU))
  have scale (D : Finset (ℕ×ℕ)) (hd : D ∈ F) :
      (2:ℝ)^(ix D) ≤ H D ∧ H D < (2:ℝ)^(ix D+1) := by
    have hn : 1 ≤ ⌊H D⌋₊ := Nat.le_floor (by simpa using (lengths D hd).1)
    have lo : (2:ℕ)^(ix D) ≤ ⌊H D⌋₊ := Nat.pow_log_le_self _ (by omega)
    have hi : ⌊H D⌋₊ < (2:ℕ)^(ix D+1) := Nat.lt_pow_succ_log_self (by decide) _
    have lor : (2:ℝ)^(ix D) ≤ (⌊H D⌋₊:ℝ) := by exact_mod_cast lo
    have hir : (⌊H D⌋₊:ℝ)+1 ≤ (2:ℝ)^(ix D+1) := by
      exact_mod_cast (Nat.succ_le_of_lt hi)
    exact ⟨lor.trans (Nat.floor_le (by linarith only [(lengths D hd).1])),
      (Nat.lt_floor_add_one (H D)).trans_le hir⟩
  have step (i : ℕ) : (∑ D ∈ F.filter (fun D => ix D = i), I D) ≤ A/(1+(i:ℝ)) := by
    have sub : F.filter (fun D => ix D = i) ⊆ F := filter_subset _ _
    have h := capped_short_common_root_dyadic_sum P (F.filter (fun D => ix D = i))
      N C q u U i Z np cn qp up Up zz u2 exterior prime
      (fun D hd => data D (sub hd)) (fun D hd => vpos D (sub hd))
      (fun D hd => v2 D (sub hd)) (fun D hd => (lengths D (sub hd)).2)
      (fun D hd => (mem_filter.mp hd).2 ▸ (scale D (sub hd)).1)
      (fun D hd => (mem_filter.mp hd).2 ▸ (scale D (sub hd)).2)
      I (fun D hd => (mem_filter.mp hd).2 ▸ upper D (sub hd))
    refine h.trans_eq ?_
    dsimp only [A]
    rw [div_mul_eq_mul_div]
  have harm : (∑ i ∈ range J, (1:ℝ)/(1+(i:ℝ))) ≤ 1+log (J:ℝ) := by
    have he : (∑ i ∈ Icc 1 J, (1:ℝ)/i) = ∑ i ∈ range J, (1:ℝ)/(1+(i:ℝ)) := by
      rw [← Nat.Ico_succ_right,sum_Ico_eq_sum_range]
      simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_one]
    rw [← he]
    simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]
      using harmonic_le_one_add_log J
  rw [← sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ i ∈ range J, A/(1+(i:ℝ)) := sum_le_sum fun i _ => step i
    _ = A*(∑ i ∈ range J, (1:ℝ)/(1+(i:ℝ))) := by simp only [mul_sum,mul_one_div]
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left harm ap
      simpa only [J,Nat.cast_add,Nat.cast_one] using hh

end Erdos708

