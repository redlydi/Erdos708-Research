import Erdos708.CappedAdaptiveFinal

namespace Erdos708
open Finset Filter Real Asymptotics
noncomputable section

/-- §11 in exactly the original near-dense regime: the cardinality lower
threshold is automatic from the single eventual deficit threshold. -/
theorem slow_actual_near_dense_integer_cover_deficit (ε : ℝ) (ep : 0<ε) :
    ∀ᶠ t : ℝ in atTop, ∀ (s M : ℕ) (A : Finset ℕ),
      A⊆window 0 M → A.Nonempty → t=log ((M:ℝ)/A.card) →
      t≤2*log (log (M:ℝ)) →
      (tau A (window s M):ℝ)≤(2+ε)*(A.card:ℝ) := by
  obtain ⟨N,T,cover⟩ := slow_actual_near_dense_integer_cover ε ep
  have Lt : Tendsto (fun M : ℕ => log (M:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have sm := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).bound
    (show (0:ℝ)<1/4 by norm_num)
  obtain ⟨M₀,H⟩ := eventually_atTop.1
    ((Lt.eventually sm).and (Lt.eventually_ge_atTop (max 1 (2*log (max 1 (N:ℝ))))))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (log (max 1 (M₀:ℝ)))] with t tT tM
  intro s M A src ne dt up
  have np : (0:ℝ)<A.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have n1 : (1:ℝ)≤A.card := by exact_mod_cast (show 1≤A.card from card_pos.mpr ne)
  have mp : (0:ℝ)<M := by
    obtain ⟨a,ma⟩ := ne
    have bw := mem_Ioc.mp (src ma)
    exact Nat.cast_pos.mpr (by omega)
  have e : exp t=(M:ℝ)/A.card := by rw [dt,exp_log (div_pos mp np)]
  have m : (M₀:ℝ)≤M := calc
    _ ≤ max 1 (M₀:ℝ) := le_max_right _ _
    _ = exp (log (max 1 (M₀:ℝ))) :=
      (exp_log (zero_lt_one.trans_le (le_max_left _ _))).symm
    _ ≤ exp t := exp_le_exp.mpr tM
    _ = (M:ℝ)/A.card := e
    _ ≤ M := div_le_self mp.le n1
  obtain ⟨small,large⟩ := H M (Nat.cast_le.mp m)
  let L := log (M:ℝ)
  have Lp : 0<L := zero_lt_one.trans_le ((le_max_left _ _).trans large)
  change ‖log L‖≤(1/4:ℝ)*‖L^(1:ℝ)‖ at small
  have Lb : log L≤(1/4:ℝ)*L := (le_abs_self _).trans
    (by simpa only [Real.norm_eq_abs,rpow_one,abs_of_pos Lp] using small)
  have Nl : (2:ℝ)*log (max 1 (N:ℝ))≤L := (le_max_right _ _).trans large
  have te : t=L-log (A.card:ℝ) := dt.trans (log_div mp.ne' np.ne')
  change t≤2*log L at up
  have nlog : log (max 1 (N:ℝ))≤log (A.card:ℝ) := by linarith only [up,Lb,Nl,te]
  have n : (N:ℝ)≤A.card := (le_max_right _ _).trans
    ((log_le_log_iff (zero_lt_one.trans_le (le_max_left _ _)) np).mp nlog)
  exact cover s M A src (Nat.cast_le.mp n) (dt ▸ tT) (dt ▸ up)

end
end Erdos708
