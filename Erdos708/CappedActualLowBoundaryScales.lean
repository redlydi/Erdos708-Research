import Erdos708.CappedActualShortRootGeometry
import Erdos708.SlowParameterBudgets
import Erdos708.CappedActualAdaptive

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §7 low total rank: an actual retained smooth profile and cubic
anchor give the ambient short-intersection mark scale and the long
canonical source quotient. -/
theorem capped_actual_adaptive_low_boundary_scales :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      ∀ (h d q : ℕ), 0<h → 0<q → q≤d →
      let N := (M:ℝ)/h
      let U := cappedAdaptiveU M A
      (M:ℝ)^(1/5:ℝ)≤N →
      (d:ℝ)^3≤N^2 →
      exp (log (M:ℝ)/60)*(U:ℝ)≤sqrt (N/(q:ℝ)) ∧
        exp (log (M:ℝ)/15)≤(M:ℝ)/↑(h*d) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),
    capped_actual_adaptive_V_budget (1/60:ℝ) (by norm_num)] with M hm small
  intro A range h d q hp qp qd N U retained cube
  let L := log (M:ℝ)
  let V := cappedAdaptiveV M A
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have Lp : 0<L := log_pos (by exact_mod_cast (show 1<M by omega))
  have hr : (0:ℝ)<h := Nat.cast_pos.mpr hp
  have qr : (0:ℝ)<q := Nat.cast_pos.mpr qp
  have qdr : (q:ℝ)≤d := by exact_mod_cast qd
  have dr : (0:ℝ)<d := qr.trans_le qdr
  have Np : 0<N := div_pos mr hr
  have vl : V≤L/60 := by
    have le := (div_le_iff₀ Lp).mp (small A range)
    linarith only [le]
  have ul : (U:ℝ)≤exp (L/60) :=
    (Nat.floor_le (exp_pos V).le).trans (exp_le_exp.mpr vl)
  have funN : (1/5:ℝ)*L≤log N := by
    have le := log_le_log (rpow_pos_of_pos mr (1/5:ℝ)) retained
    rw [log_rpow mr] at le
    exact le
  have ld := log_le_log (pow_pos dr 3) cube
  change log ((d:ℝ)^3)≤log (N^2) at ld
  rw [log_pow,log_pow] at ld
  norm_num at ld
  have lq := log_le_log qr qdr
  have root : exp (L/30)≤sqrt (N/(q:ℝ)) := by
    apply (log_le_log_iff (exp_pos _) (sqrt_pos.2 (div_pos Np qr))).mp
    rw [log_exp,log_sqrt (div_nonneg Np.le qr.le),log_div Np.ne' qr.ne']
    linarith only [funN,ld,lq]
  constructor
  · exact (mul_le_mul_of_nonneg_left ul (exp_pos _).le).trans
      (by rw [← exp_add,show L/60+L/60=L/30 by ring]; exact root)
  · have eqH : (M:ℝ)/↑(h*d)=N/(d:ℝ) := by dsimp [N]; push_cast; rw [div_div]
    rw [eqH]
    apply (log_le_log_iff (exp_pos _) (div_pos Np dr)).mp
    rw [log_exp,log_div Np.ne' dr.ne']
    linarith only [funN,ld]

/-- Short compatible pairs supply an actual large full atom in the
complement. The floor cutoff retains the source logarithmic scale. -/
theorem capped_actual_short_root_large_mark (M : ℕ) (D : Finset (ℕ×ℕ))
    (r : ℕ) (rp : 0<r) (rank : D.card≤r)
    (room : 2 ≤ log (M:ℝ)/(60*(r:ℝ)))
    (large : exp (log (M:ℝ)/60)<(D.prod cappedActualAtomValue:ℕ)) :
    let Z := ⌊exp (log (M:ℝ)/(60*(r:ℝ)))⌋₊
    1<Z ∧ log (M:ℝ)/(120*(r:ℝ))≤log (Z:ℝ) ∧
      ∃ u∈D, Z≤cappedActualAtomValue u := by
  intro Z
  let L := log (M:ℝ)/5
  let B := ⌊exp (L/12)⌋₊
  have room' : 2≤L/(12*(r:ℝ)) := by convert room using 1; dsimp [L]; ring
  obtain ⟨z,zb,lz,_⟩ := slow_low_rank_integer_cutoffs L (exp (L/6)) r rp room' le_rfl
  have Zeq : ⌊exp (L/(12*(r:ℝ)))⌋₊=Z := by
    congr 2
    dsimp [L]
    ring
  rw [Zeq] at z zb lz
  refine ⟨z,?_,?_⟩
  · convert lz using 1
    dsimp [L]
    ring
  · by_contra! h
    have le : D.prod cappedActualAtomValue≤Z^D.card := by
      rw [← prod_const]
      exact prod_le_prod' (fun u hu => (h u hu).le)
    have leB := le.trans ((Nat.pow_le_pow_right (by omega : 0<Z) rank).trans zb)
    have Bexp : (B:ℝ)≤exp (log (M:ℝ)/60) := by
      have hh : (B:ℝ)≤exp (L/12) := Nat.floor_le (exp_pos _).le
      simpa only [show L/12=log (M:ℝ)/60 by dsimp [L]; ring] using hh
    exact (not_le_of_gt large) ((by exact_mod_cast leB : ((D.prod cappedActualAtomValue:ℕ):ℝ)≤B).trans Bexp)

end
end Erdos708
