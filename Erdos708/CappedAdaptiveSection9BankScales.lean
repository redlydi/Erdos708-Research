import Erdos708.CappedAdaptiveBankGeometry

namespace Erdos708
open Finset Filter Real
noncomputable section

/-- §9: the cube threshold and the adaptive P₀ are below the square
root of the exact small-rare quotient. The regular clipping cutoff
therefore omits at most one factor and all included quotients meet the
same marker length threshold. The value 1 also covers no rare label. -/
theorem capped_actual_adaptive_small_rare_scales :
    ∀ᶠ M : ℕ in atTop, ∀ A : Finset ℕ,
      cappedAdaptiveT M A ≤ (3/10:ℝ)*log (M:ℝ) →
      (log (log (log (M:ℝ))))^2 ≤ cappedAdaptiveT M A →
      ∀ (h e : ℕ), 0<h → 0<e →
      let N := (M:ℝ)/h
      let T := exp (log N/3)
      let P₀ := cappedAdaptivePZero M A
      (M:ℝ)^(1/5:ℝ)≤N →
      (e:ℝ)≤T →
      let N' := N/(e:ℝ)
      let Y := max (e:ℝ) P₀
      let cutoff := N'/Y
      P₀≤T ∧ T≤sqrt N' ∧ 0<Y ∧ Y≤N' ∧ N'≤cutoff^2 ∧
        ∀ q : ℕ, 0<q → (q:ℝ)≤cutoff →
          Y≤(M:ℝ)/↑(h*e*q) := by
  filter_upwards [eventually_ge_atTop (2:ℕ),capped_actual_adaptive_bank_geometry,
    capped_actual_adaptive_lower_scales 1 le_rfl] with M hm geo scales
  intro A range lower h e hp ep N T P₀ retained eT N' Y cutoff
  let L := log (M:ℝ)
  let ell := cappedAdaptiveEll M A
  let κ := cappedAdaptiveKappa M A
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr (by omega)
  have Lp : 0<L := log_pos (by exact_mod_cast (show 1<M by omega))
  have hr : (0:ℝ)<h := Nat.cast_pos.mpr hp
  have er : (0:ℝ)<e := Nat.cast_pos.mpr ep
  have Np : 0<N := div_pos mr hr
  have N'p : 0<N' := div_pos Np er
  have Tp : 0<T := exp_pos _
  obtain ⟨_,_,e21,p16,_,_,_⟩ := geo A range lower P₀ le_rfl
  have Pp : 0<P₀ := by linarith only [p16]
  obtain ⟨f1,_,_⟩ := scales A (by simpa only [one_pow,one_mul] using lower)
  have ellp : 0<ell := (by norm_num : (0:ℝ)<21).trans_le e21
  have Fp : 0<cappedAdaptiveF M A := zero_lt_one.trans_le f1
  have κb : κ≤1/21 := one_div_le_one_div_of_le (by norm_num)
    (by simpa only [mul_one] using mul_le_mul e21 f1 zero_le_one ellp.le)
  have ln : (1/5:ℝ)*L≤log N := by
    have q := log_le_log (rpow_pos_of_pos mr (1/5:ℝ)) retained
    rw [log_rpow mr] at q
    exact q
  have Psmall : P₀≤T := by
    apply (log_le_log_iff Pp Tp).mp
    change log ((M:ℝ)^(κ/4))≤log (exp (log N/3))
    rw [log_rpow mr,log_exp]
    have hb := mul_le_mul_of_nonneg_right κb Lp.le
    nlinarith only [hb,ln,Lp]
  have cube : T^3=N := by
    change (exp (log N/3))^3=N
    rw [← exp_nat_mul,show (↑(3:ℕ):ℝ)*(log N/3)=log N by push_cast; ring,exp_log Np]
  have ebound : T≤sqrt N' := by
    apply le_sqrt_of_sq_le
    apply (le_div_iff₀ er).mpr
    exact (mul_le_mul_of_nonneg_left eT (sq_nonneg T)).trans_eq (by simpa only [pow_succ] using cube)
  have YT : Y≤T := max_le eT Psmall
  have Yp : 0<Y := er.trans_le (le_max_left _ _)
  have Y1 : 1≤Y := (show (1:ℝ)≤P₀ by linarith only [p16]).trans (le_max_right _ _)
  have Ysq : Y^2≤N' := by
    have q := pow_le_pow_left₀ Yp.le (YT.trans ebound) 2
    rwa [sq_sqrt N'p.le] at q
  have YN : Y≤N' := (le_self_pow₀ Y1 (by decide : (2:ℕ)≠0)).trans Ysq
  have cut : N'≤cutoff^2 := by
    dsimp [cutoff]
    rw [div_pow]
    apply (le_div_iff₀ (sq_pos_of_pos Yp)).mpr
    simpa only [pow_two] using mul_le_mul_of_nonneg_left Ysq N'p.le
  refine ⟨Psmall,ebound,Yp,YN,cut,?_⟩
  intro q qp qcut
  have qr : (0:ℝ)<q := Nat.cast_pos.mpr qp
  have hq : (q:ℝ)*Y≤N' := (le_div_iff₀ Yp).mp qcut
  have E : (M:ℝ)/↑(h*e*q)=N'/(q:ℝ) := by dsimp [N',N]; push_cast; rw [div_div,div_div,mul_assoc]
  rw [E]
  exact (le_div_iff₀ qr).mpr (by simpa only [mul_comm] using hq)

end
end Erdos708
