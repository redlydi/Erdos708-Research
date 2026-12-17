import Erdos708.CappedAdaptiveFinal

namespace Erdos708
open Finset Filter Real Asymptotics
noncomputable section

/-- §11: a level cover dominates each nondecreasing capped prime layer.
This is the sparse-range weak comparison needed by the integer reduction. -/
theorem slow_actual_capped_objective_le_level_cover (A : Finset ℕ) (s M : ℕ)
    (z : ℕ→ℝ) (bounds : ∀ a∈A, 0<a ∧ a≤M)
    (price : ∀ p∈primesTo M, 0≤z p) :
    objective A (window s M) (cappedActualLoad M z)≤(H M A (window s M):ℝ) := by
  let I := window s M
  let X := cappedActualLoad M z
  have posI (B : Finset ℕ) (sub : B⊆I) : ∀ b∈B, 0<b :=
    fun b hb => (Nat.zero_le s).trans_lt (mem_Ioc.mp (sub hb)).1
  have exist : (sizes I (Covers M A)).Nonempty :=
    ⟨I.card,I,Finset.Subset.rfl,whole_window_covers s bounds,rfl⟩
  obtain ⟨B,hB,cov,card⟩ := Nat.sInf_mem exist
  have dom : A.sum X≤B.sum X := by
    change (∑ a∈A,∑ p∈primesTo M,min (z p*(a.factorization p:ℝ)) 1)≤
      ∑ b∈B,∑ p∈primesTo M,min (z p*(b.factorization p:ℝ)) 1
    rw [sum_comm (s:=A),sum_comm (s:=B)]
    apply sum_le_sum
    intro p pp
    let f := fun j : ℕ => min (z p*(j:ℝ)) 1
    have mono : Monotone f := fun a b ab =>
      min_le_min (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ab) (price p pp)) le_rfl
    have r := monotone_valuation_transfer (mem_filter.mp pp).2 bounds (posI B hB) cov f mono
    simpa only [f,Nat.cast_zero,mul_zero,min_eq_left zero_le_one,sub_zero] using r
  have pen : (∑ b∈B,max (X b-1) 0)≤∑ b∈I,max (X b-1) 0 :=
    sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => le_max_right _ _)
  have bd : B.sum X≤(B.card:ℝ)+∑ b∈B,max (X b-1) 0 := by
    rw [show (B.card:ℝ)=∑ _b∈B,(1:ℝ) by simp,← sum_add_distrib]
    apply sum_le_sum
    intro b hb
    linarith only [le_max_left (X b-1) (0:ℝ)]
  change A.sum X-(∑ b∈I,max (X b-1) 0)≤(H M A I:ℝ)
  rw [H,← card]
  linarith only [dom,pen,bd]

/-- §11: conditional on the cited sparse level-cover bound, the capped
objective is controlled at every vanishing density, uniformly. -/
theorem slow_actual_vanishing_capped_dual_of_sparse (ε : ℝ) (ep : 0<ε)
    (sparse : ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ),
      A⊆window 0 M → A.Nonempty → (A.card:ℝ)≤(M:ℝ)^(3/4:ℝ) →
      (H M A (window s M):ℝ)≤(2+ε)*(A.card:ℝ)) :
    ∀ᶠ t : ℝ in atTop, ∀ (s M : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A⊆window 0 M → A.Nonempty → t=log ((M:ℝ)/A.card) →
      (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
      objective A (window s M) (cappedActualLoad M z)≤(2+ε)*(A.card:ℝ) := by
  have adaptive := capped_actual_adaptive_upper_dual ε ep
  obtain ⟨R,R1,ad⟩ := adaptive
  have Rp : 0<R := zero_lt_one.trans_le R1
  have dT : Tendsto (fun M : ℕ => log (log (M:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have little := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ)<1)).bound
    (show 0<1/R^2 by positivity)
  have lowerEst : ∀ᶠ M : ℕ in atTop, R^2*(log (log (log (M:ℝ))))^2≤log (log (M:ℝ)) := by
    filter_upwards [dT.eventually little,dT.eventually_ge_atTop (1:ℝ)] with M small D1
    let D := log (log (M:ℝ))
    change ‖(log D)^(2:ℝ)‖ ≤ (1/R^2)*‖D^(1:ℝ)‖ at small
    change (1:ℝ)≤D at D1
    have dd : (log D)^2≤(1/R^2)*D := by
      simpa only [rpow_one,rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (log D)),
        abs_of_nonneg (zero_le_one.trans D1)] using small
    have q := mul_le_mul_of_nonneg_left dd (sq_nonneg R)
    rwa [show R^2*(1/R^2*D)=D by field_simp [Rp.ne']] at q
  obtain ⟨M₀,H₀⟩ := eventually_atTop.1
    (sparse.and (ad.and (lowerEst.and (dT.eventually_ge_atTop (1:ℝ)))))
  filter_upwards [slow_eventual_actual_capped_dual_t ε ep,
    eventually_ge_atTop (log (max 1 (M₀:ℝ)))] with t near ht
  intro s M A z src ne dt pr
  have bounds (a : ℕ) (ha : a∈A) : 0<a ∧ a≤M := by
    simpa only [window,mem_Ioc,zero_add] using src ha
  have nea := ne
  obtain ⟨a,ha⟩ := nea
  have mr : (0:ℝ)<M := Nat.cast_pos.mpr ((bounds a ha).1.trans_le (bounds a ha).2)
  have nr : (0:ℝ)<A.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have n1 : (1:ℝ)≤A.card := by exact_mod_cast (show 1≤A.card from card_pos.mpr ne)
  have e : exp t=(M:ℝ)/A.card := by rw [dt,exp_log (div_pos mr nr)]
  have bound : (M₀:ℝ)≤M := calc
    _ ≤ max 1 (M₀:ℝ) := le_max_right _ _
    _ = exp (log (max 1 (M₀:ℝ))) := (exp_log (zero_lt_one.trans_le (le_max_left _ _))).symm
    _ ≤ exp t := exp_le_exp.mpr ht
    _ = (M:ℝ)/A.card := e
    _ ≤ M := div_le_self mr.le n1
  obtain ⟨sparseM,adM,loM,d1⟩ := H₀ M (Nat.cast_le.mp bound)
  let L := log (M:ℝ)
  let D := log L
  by_cases d : t≤D
  · exact near s M A z src ne dt (d.trans (by linarith only [d1])) pr
  by_cases high : t≤L/4
  · have Lp : 0<L := by
      apply lt_of_not_ge
      intro L0
      have hh : t≤0 := high.trans (by linarith only [L0])
      exact d (hh.trans (zero_le_one.trans d1))
    have deq : cappedAdaptiveT M A=t := dt.symm
    exact (adM s A z src ne pr
      (deq.trans_le (high.trans (by linarith only [Lp])))
      (deq.symm ▸ loM.trans (le_of_lt (lt_of_not_ge d))))
  have sparseCard : (A.card:ℝ)≤(M:ℝ)^(3/4:ℝ) := by
    rw [rpow_def_of_pos mr]
    have eq : t=L-log (A.card:ℝ) := dt.trans (log_div mr.ne' nr.ne')
    rw [← exp_log nr]
    exact exp_le_exp.mpr (by linarith only [eq,lt_of_not_ge high])
  exact (slow_actual_capped_objective_le_level_cover A s M z bounds
    (fun p pp => (pr p pp).1)).trans (sparseM s A src ne sparseCard)

/-- §11: the integer conclusion at every vanishing density, conditional
on the same independent sparse level-cover statement as the source. -/
theorem slow_actual_integer_uniform_of_sparse (ε : ℝ) (ep : 0<ε) (eu : ε≤1)
    (sparse : ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ),
      A⊆window 0 M → A.Nonempty → (A.card:ℝ)≤(M:ℝ)^(3/4:ℝ) →
      (H M A (window s M):ℝ)≤(2+ε/4)*(A.card:ℝ)) :
    ∃ N : ℕ, ∃ T : ℝ, ∀ (n : ℕ) (t : ℝ), N≤n → T≤t →
      ∀ (s M : ℕ) (A : Finset ℕ), A.card=n → 4*n≤M →
        A⊆window 0 M → t=log ((M:ℝ)/n) →
        (tau A (window s M):ℝ)≤(2+ε)*n := by
  classical
  have dual := slow_actual_vanishing_capped_dual_of_sparse (ε/4) (by positivity) sparse
  obtain ⟨T,hT⟩ := eventually_atTop.1 dual
  obtain ⟨N,hN⟩ := eventually_atTop.1 (slow_integer_obstruction ε ep eu)
  refine ⟨N+1,T,?_⟩
  intro n t hn ht s M A size wide src te
  have np : 0 < n := by omega
  have obstruction := hN n (by omega)
  by_contra! bad
  have bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M := by
    intro a ha
    obtain ⟨lo,hi⟩ := mem_Ioc.mp (src ha)
    exact ⟨lo,by simpa only [zero_add] using hi⟩
  obtain ⟨B,bs,low,z,price,gap⟩ := obstruction A M s size wide bounds bad
  have bn : B.card ≤ n := by rw [← size]; exact card_le_card bs
  have nr : (0:ℝ) < n := by exact_mod_cast np
  have mr : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have br : (0:ℝ) < B.card :=
    lt_of_lt_of_le (by positivity : 0 < ε*(n:ℝ)/16) low
  have bp : 0 < B.card := by exact_mod_cast br
  have bn' : (B.card:ℝ) ≤ n := by exact_mod_cast bn
  have logUpper := Real.log_le_log br bn'
  have logLower := Real.log_le_log (show 0 < ε*(n:ℝ)/16 by positivity) low
  rw [Real.log_div (mul_ne_zero ep.ne' nr.ne') (by norm_num : (16:ℝ) ≠ 0),
    Real.log_mul ep.ne' nr.ne'] at logLower
  have eqB : Real.log ((M:ℝ)/B.card) = Real.log (M:ℝ)-Real.log (B.card:ℝ) :=
    Real.log_div mr.ne' br.ne'
  have eqN : t = Real.log (M:ℝ)-Real.log (n:ℝ) :=
    te.trans (Real.log_div mr.ne' nr.ne')
  have eqC : Real.log (16/ε) = Real.log 16-Real.log ε :=
    Real.log_div (by norm_num) ep.ne'
  have lower : T ≤ Real.log ((M:ℝ)/B.card) := by
    linarith only [ht,eqB,eqN,logUpper]
  exact (not_lt_of_ge (hT _ lower s M B z (bs.trans src) (card_pos.mp bp) rfl price)) gap


/-- §11: the uncapped all-vanishing-density statement, conditional
on the same independent sparse level-cover statement as the source. -/
theorem slow_actual_vanishing_dual_of_sparse (ε : ℝ) (ep : 0<ε)
    (sparse : ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ),
      A⊆window 0 M → A.Nonempty → (A.card:ℝ)≤(M:ℝ)^(3/4:ℝ) →
      (H M A (window s M):ℝ)≤(2+ε)*(A.card:ℝ)) :
    ∀ᶠ t : ℝ in atTop, ∀ (s M : ℕ) (A : Finset ℕ) (z : ℕ→ℝ),
      A⊆window 0 M → A.Nonempty → t=log ((M:ℝ)/A.card) →
      (∀ p∈primesTo M, 0≤z p ∧ z p≤1) →
      objective A (window s M) (fun b => ∑ p∈primesTo M,z p*(b.factorization p:ℝ))≤
        (2+ε)*(A.card:ℝ) := by
  filter_upwards [slow_actual_vanishing_capped_dual_of_sparse ε ep sparse] with t upper
  intro s M A z src ne dt pr
  have bounds (a : ℕ) (ha : a∈A) : 0<a ∧ a≤M := by
    simpa only [window,mem_Ioc,zero_add] using src ha
  have cap := objective_le_capped A M s (primesTo M) z bounds
    (fun p pp => (mem_filter.mp pp).2) (fun p pp => (pr p pp).1)
  exact cap.trans (upper s M A z src ne dt pr)


/-- §11: a single eventual deficit threshold suffices for the broader
integer result under the original independent sparse level-cover bound. -/
theorem slow_actual_vanishing_integer_of_sparse (ε : ℝ) (ep : 0<ε)
    (sparse : ∀ᶠ M : ℕ in atTop, ∀ (s : ℕ) (A : Finset ℕ),
      A⊆window 0 M → A.Nonempty → (A.card:ℝ)≤(M:ℝ)^(3/4:ℝ) →
      (H M A (window s M):ℝ)≤(2+min ε 1/4)*(A.card:ℝ)) :
    ∀ᶠ t : ℝ in atTop, ∀ (s M : ℕ) (A : Finset ℕ),
      A⊆window 0 M → A.Nonempty → t=log ((M:ℝ)/A.card) →
      (tau A (window s M):ℝ)≤(2+ε)*(A.card:ℝ) := by
  let e := min ε 1
  have e0 : 0<e := lt_min ep zero_lt_one
  have e1 : e≤1 := min_le_right _ _
  obtain ⟨N,T,large⟩ := slow_actual_integer_uniform_of_sparse e e0 e1 sparse
  have Lt : Tendsto (fun M : ℕ => (M:ℝ)^(3/4:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/4)).comp tendsto_natCast_atTop_atTop
  obtain ⟨M₀,HM⟩ := eventually_atTop.1 (sparse.and (Lt.eventually_ge_atTop (N:ℝ)))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (log (max 1 (M₀:ℝ))),
    eventually_ge_atTop (log 4)] with t tT tM t4
  intro s M A src ne dt
  have np : (0:ℝ)<A.card := Nat.cast_pos.mpr (card_pos.mpr ne)
  have n1 : (1:ℝ)≤A.card := by exact_mod_cast (show 1≤A.card from card_pos.mpr ne)
  have bounds (a : ℕ) (ha : a∈A) : 0<a ∧ a≤M := by
    simpa only [window,mem_Ioc,zero_add] using src ha
  have mp : (0:ℝ)<M := by
    obtain ⟨a,ma⟩ := ne
    exact Nat.cast_pos.mpr ((bounds a ma).1.trans_le (bounds a ma).2)
  have ex : exp t=(M:ℝ)/A.card := by rw [dt,exp_log (div_pos mp np)]
  have m : (M₀:ℝ)≤M := calc
    _ ≤ max 1 (M₀:ℝ) := le_max_right _ _
    _ = exp (log (max 1 (M₀:ℝ))) :=
      (exp_log (zero_lt_one.trans_le (le_max_left _ _))).symm
    _ ≤ exp t := exp_le_exp.mpr tM
    _ = (M:ℝ)/A.card := ex
    _ ≤ M := div_le_self mp.le n1
  obtain ⟨coverSparse,largePower⟩ := HM M (Nat.cast_le.mp m)
  have h4 : 4*A.card≤M := by
    have q := exp_le_exp.mpr t4
    rw [exp_log (by norm_num : (0:ℝ)<4),ex] at q
    exact_mod_cast (le_div_iff₀ np).mp q
  by_cases small : (A.card:ℝ)≤(M:ℝ)^(3/4:ℝ)
  · have tau : (tau A (window s M):ℝ)≤(H M A (window s M):ℝ) :=
      Nat.cast_le.mpr (tau_le_H s bounds)
    exact (tau.trans (coverSparse s A src ne small)).trans
      (mul_le_mul_of_nonneg_right
        (by have q : e≤ε := min_le_left _ _; change (2+e/4:ℝ)≤2+ε; linarith only [q,e0]) np.le)
  · have Nle : N≤A.card := Nat.cast_le.mp (largePower.trans (le_of_lt (lt_of_not_ge small)))
    exact (large A.card t Nle tT s M A rfl h4 src dt).trans
      (mul_le_mul_of_nonneg_right (add_le_add_left (min_le_left ε (1:ℝ)) 2) np.le)

end
end Erdos708
