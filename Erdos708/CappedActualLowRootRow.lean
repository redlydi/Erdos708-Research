import Erdos708.CappedActualRootGeometry
import Erdos708.CappedActualShortRootBins
import Erdos708.CappedActualShortBanks
import Erdos708.CappedActualLowBoundaryScales

namespace Erdos708
open Finset Real

theorem capped_actual_exact_bank_sieve_upper (s M k U W : ℕ)
    (kp : 0 < k) (hw : 2 ≤ W) (wu : W ≤ U) (len : (W:ℝ) ≤ (M:ℝ)/k) :
    ((cappedActualExactBank s M k U).card:ℝ) ≤ 72*((M:ℝ)/k)/log W := by
  have Kreal : (0:ℝ) < k := Nat.cast_pos.mpr kp
  have subWU : primesTo W ⊆ primesTo U := by
    intro r hr
    obtain ⟨hl,pr⟩ := mem_filter.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hl).trans_le (Nat.add_le_add_right wu 1)),pr⟩
  let X := (window s M).filter (fun b => k*1 ∣ b ∧ ∀ r ∈ primesTo W, ¬r ∣ b/k)
  have sub : cappedActualExactBank s M k U ⊆ X := by
    intro b hb
    obtain ⟨bw,kb,_,clean⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨bw,by simpa using kb,fun r h => clean r (subWU h)⟩
  have fl (x : ℕ) : ⌊(x:ℝ)/k⌋₊ = x/k := by
    apply le_antisymm
    · apply (Nat.le_div_iff_mul_le kp).mpr
      have b := (le_div_iff₀ Kreal).mp (Nat.floor_le
        (show 0 ≤ (x:ℝ)/k by positivity))
      exact_mod_cast b
    · apply Nat.le_floor
      apply (le_div_iff₀ Kreal).mpr
      exact_mod_cast Nat.div_mul_le_self x k
  have hw' : (2:ℝ) ≤ W := by exact_mod_cast hw
  have count := selberg_real_short_window ((s:ℝ)/k) ((M:ℝ)/k)
    W (by positivity) hw' len (primesTo W) (fun r rp rl =>
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp rl)),rp⟩)
  rw [← add_div,← Nat.cast_add,fl,fl] at count
  have card : (X.card:ℝ) ≤ 72*((M:ℝ)/k)/log W := by
    unfold X
    rw [anchor_exact_profile_quotient s M k 1 (primesTo W) kp (by decide)
      (fun r hr => (mem_filter.mp hr).2)
      (fun r hr => fun h => (Nat.Prime.ne_one (mem_filter.mp hr).2) (Nat.dvd_one.mp h)),Nat.mul_one]
    exact count
  exact (Nat.cast_le.mpr (card_le_card sub)).trans card

theorem capped_actual_exact_bank_short_upper (s M k U : ℕ)
    (kp : 0 < k) (low : 1 ≤ (M:ℝ)/k) (short : (M:ℝ)/k < U) :
    let H := (M:ℝ)/k
    let i := Nat.log 2 ⌊H⌋₊
    ((cappedActualExactBank s M k U).card:ℝ) ≤ (144/log 2)*H/(1+(i:ℝ)) := by
  intro H i
  have H0 : 0 < H := zero_lt_one.trans_le low
  have kpR : (0:ℝ) < k := Nat.cast_pos.mpr kp
  have l2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have l2' : log (2:ℝ) ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have nf : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by simpa using low)
  have lo : (2:ℕ)^i ≤ ⌊H⌋₊ := Nat.pow_log_le_self _ (by omega)
  have hi : ⌊H⌋₊ < (2:ℕ)^(i+1) := Nat.lt_pow_succ_log_self (by decide) _
  have lor : (((2:ℕ)^i:ℕ):ℝ) ≤ H :=
    (Nat.cast_le.mpr lo).trans (Nat.floor_le H0.le)
  by_cases iz : i = 0
  · have H2 : H ≤ 2 := by
      have hr : (⌊H⌋₊:ℝ)+1 ≤ (2:ℝ)^(i+1) := by exact_mod_cast Nat.succ_le_of_lt hi
      have hh := (Nat.lt_floor_add_one H).le.trans hr
      simpa [iz] using hh
    have card : ((cappedActualExactBank s M k U).card:ℝ) ≤ (countLevel (window s M) k:ℝ) := by
      apply Nat.cast_le.mpr
      exact card_le_card (fun b hb => mem_filter.mpr
        ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2.1⟩)
    have err := (abs_le.mp (selberg_window_floor_error s M k kp)).2
    have add : ((cappedActualExactBank s M k U).card:ℝ) ≤ 3 := by
      change (countLevel (window s M) k:ℝ)-H≤1 at err
      linarith only [card,err,H2]
    have three : (3:ℝ) ≤ 144/log 2 := (le_div_iff₀ l2).mpr (by linarith only [l2'])
    rw [iz]
    simp only [Nat.cast_zero,add_zero,div_one]
    exact add.trans (three.trans (le_mul_of_one_le_right (by positivity) low))
  · have ip : 0 < i := Nat.pos_of_ne_zero iz
    have iR : (0:ℝ) < i := Nat.cast_pos.mpr ip
    have i1 : (1:ℝ) ≤ i := by exact_mod_cast ip
    have hw : 2 ≤ (2:ℕ)^i := by
      simpa using (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show (1:ℕ) ≤ i from ip))
    have wu : (2:ℕ)^i ≤ U := by exact_mod_cast lor.trans short.le
    have z := capped_actual_exact_bank_sieve_upper s M k U (2^i) kp hw wu lor
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at z
    change _ ≤ 72*H/((i:ℝ)*log 2) at z
    refine z.trans ?_
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have e : (144/log 2)*H*((i:ℝ)*log 2) = 144*H*i := by
      field_simp [l2.ne']; ring
    rw [e]
    nlinarith only [mul_nonneg H0.le (sub_nonneg.mpr i1)]

/-- The actual compatible exact-bank row, with the long lcm contribution
and the entire short aggregate both paid at their own scales. -/
theorem capped_actual_low_rank_exact_bank_row
    (s M h q U Z : ℕ) (P D : Finset (ℕ×ℕ)) (F : Finset (Finset (ℕ×ℕ)))
    (mp : 0 < M) (hp : 0 < h) (qp : 0 < q) (hu : 2 ≤ U) (zz : 1 < Z)
    (prime : ∀ a ∈ P, a.1.Prime ∧ 0 < a.2) (base : D ⊆ P)
    (support : ∀ E ∈ F, E ⊆ P)
    (compatible : ∀ E ∈ F, Set.InjOn Prod.fst (↑(D∪E) : Set (ℕ×ℕ))) :
    let v := cappedActualAtomValue
    let u := D.prod v
    let N := (M:ℝ)/h
    let H := fun E : Finset (ℕ×ℕ) => N/((q:ℝ)*(u.lcm (E.prod v):ℕ))
    let label := fun E : Finset (ℕ×ℕ) => h*q*E.prod v
    (∀ p : ℕ, p.Prime → p ∣ u → U < p) →
    (q:ℝ)*(u:ℝ)^2 ≤ N →
    (∀ E ∈ F, (q:ℝ)*((E.prod v:ℕ):ℝ)^2 ≤ N) →
    (∀ E ∈ F, cappedActualExactBank s M (label D) U ∩ cappedActualExactBank s M (label E) U =
      cappedActualExactBank s M ((label D).lcm (label E)) U) →
    (∀ E ∈ F, H E < U → 1 ≤ H E ∧ ∃ a ∈ E, Z ≤ v a) →
    let K := 6+2*log 4+16/log 2
    let μ := ∑ a ∈ P, (1:ℝ)/(v a:ℕ)
    (∑ E ∈ F, ((cappedActualExactBank s M (label D) U ∩
        cappedActualExactBank s M (label E) U).card:ℝ)) ≤
      (72*(N/q)/log U)*((2:ℝ)^D.card*exp μ/u) +
      ((144/log 2)*(N/((q:ℝ)*u)))*((2*K/log Z)*exp μ)*
        (1+log ((Nat.log 2 U:ℝ)+1)) := by
  classical
  intro v u N H label ext u2 v2 intersect short K μ
  let I (E : Finset (ℕ×ℕ)) : ℝ := ((cappedActualExactBank s M (label D) U ∩
    cappedActualExactBank s M (label E) U).card:ℝ)
  let A := F.filter (fun E => H E < U)
  let B := F.filter (fun E => ¬H E < U)
  have vp (E : Finset (ℕ×ℕ)) (sub : E ⊆ P) : 0 < E.prod v :=
    prod_pos fun a ha => pow_pos (prime a (sub ha)).1.pos _
  have up : 0 < u := vp D base
  have labp (E : Finset (ℕ×ℕ)) (sub : E ⊆ P) : 0 < label E :=
    Nat.mul_pos (Nat.mul_pos hp qp) (vp E sub)
  have ell (E : Finset (ℕ×ℕ)) : (label D).lcm (label E) = h*q*(u.lcm (E.prod v)) := by
    simp only [label,u,Nat.lcm_mul_left]
  have hel (E : Finset (ℕ×ℕ)) : (M:ℝ)/↑((label D).lcm (label E)) = H E := by
    rw [ell]
    simp only [H,N,Nat.cast_mul]
    ring
  have IE (E : Finset (ℕ×ℕ)) (eF : E ∈ F) :
      I E = ((cappedActualExactBank s M ((label D).lcm (label E)) U).card:ℝ) := by
    unfold I
    rw [intersect E eF]
  have lU : 0 < log (U:ℝ) := log_pos (by exact_mod_cast (show 1<U by omega))
  have N0 : 0 < N := by dsimp [N]; positivity
  have Pt (E : Finset (ℕ×ℕ)) (eB : E ∈ B) :
      I E ≤ (72*(N/q)/log U)*(1/((u.lcm (E.prod v):ℕ):ℝ)) := by
    obtain ⟨eF,el⟩ := mem_filter.mp eB
    rw [IE E eF]
    have z := capped_actual_exact_bank_sieve_upper s M ((label D).lcm (label E)) U U
      (Nat.lcm_pos (labp D base) (labp E (support E eF))) hu le_rfl
      (by rw [hel]; exact le_of_not_gt el)
    rw [hel] at z
    refine z.trans_eq ?_
    unfold H
    have q0 : (0:ℝ) < q := Nat.cast_pos.mpr qp
    have g0 : (0:ℝ) < u.lcm (E.prod v) := Nat.cast_pos.mpr (Nat.lcm_pos up (vp E (support E eF)))
    field_simp [lU.ne',q0.ne',g0.ne']
    ring
  have LB := capped_actual_compatible_atom_lcm_sum P D B (fun a ha => (prime a ha).1)
    base (fun E eB => support E (mem_filter.mp eB).1)
    (fun E eB => compatible E (mem_filter.mp eB).1)
  have LB' : (∑ E ∈ B,I E) ≤ (72*(N/q)/log U)*((2:ℝ)^D.card*exp μ/u) := by
    refine (sum_le_sum Pt).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left LB (by positivity)
  have SA := capped_short_common_root_all_bins P A N (144/log 2) q u U Z
    N0 (by positivity) qp up (by omega) zz u2 ext prime
    (fun E eA => ⟨support E (mem_filter.mp eA).1,
      (short E (mem_filter.mp eA).1 (mem_filter.mp eA).2).2⟩)
    (fun E eA => vp E (support E (mem_filter.mp eA).1))
    (fun E eA => v2 E (mem_filter.mp eA).1)
    (fun E eA => ⟨(short E (mem_filter.mp eA).1 (mem_filter.mp eA).2).1,(mem_filter.mp eA).2⟩)
    I (by
      intro E eA
      obtain ⟨eF,el⟩ := mem_filter.mp eA
      rw [IE E eF]
      have z := capped_actual_exact_bank_short_upper s M ((label D).lcm (label E)) U
        (Nat.lcm_pos (labp D base) (labp E (support E eF)))
        (by rw [hel]; exact (short E eF el).1) (by rwa [hel])
      simpa only [hel] using z)
  have split := sum_filter_add_sum_filter_not F (fun E => H E < U) I
  change (∑ E ∈ A, I E)+(∑ E ∈ B,I E) = ∑ E ∈ F,I E at split
  change (∑ E ∈ F,I E) ≤ _
  rw [← split]
  linarith only [LB',SA]

/-- The actual source family can include incompatible anchors: such
intersections vanish, and compatible anchors have injective complements. -/
theorem capped_actual_low_rank_original_anchor_row
    (s M h U r : ℕ) (P D : Finset (ℕ×ℕ)) (F : Finset (Finset (ℕ×ℕ)))
    (q : ℕ×ℕ) (mp : 0 < M) (hp : 0 < h) (hu : 2 ≤ U) (rp : 0 < r)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ h → p ≤ U)
    (pr : ∀ a ∈ P, a.1.Prime ∧ U < a.1 ∧ 0 < a.2)
    (base : D ∈ F) :
    let v := cappedActualAtomValue
    let N := (M:ℝ)/h
    (∀ E ∈ F, E ⊆ P ∧ q ∈ E ∧ E.card ≤ r ∧
      Set.InjOn Prod.fst (↑E : Set (ℕ×ℕ)) ∧
      ((E.prod v:ℕ):ℝ)^2 ≤ N*(v q:ℝ)) →
    exp (log (M:ℝ)/60)*(U:ℝ) ≤ sqrt (N/(v q:ℝ)) →
    2 ≤ log (M:ℝ)/(60*(r:ℝ)) →
    let Z := ⌊exp (log (M:ℝ)/(60*(r:ℝ)))⌋₊
    let K := 6+2*log 4+16/log 2
    let μ := ∑ a ∈ P, (1:ℝ)/(v a:ℕ)
    let d := D.prod v
    (∑ E ∈ F, ((cappedActualExactBank s M (h*d) U ∩
        cappedActualExactBank s M (h*E.prod v) U).card:ℝ)) ≤
      (72*(N/(v q:ℝ))/log U)*((2:ℝ)^(D.erase q).card*exp μ/((D.erase q).prod v:ℕ)) +
      ((144/log 2)*(N/(d:ℝ)))*((2*K/log Z)*exp μ)*
        (1+log ((Nat.log 2 U:ℝ)+1)) := by
  classical
  intro v N fam scale room Z K μ d
  let G := F.filter (fun E => Set.InjOn Prod.fst (↑(D∪E) : Set (ℕ×ℕ)))
  let B := G.image (fun E => E.erase q)
  let A := D.erase q
  let u := A.prod v
  let qv := v q
  obtain ⟨ds,dq,dr,di,db⟩ := fam D base
  have qP : q ∈ P := ds dq
  have qpos : 0 < qv := pow_pos (pr q qP).1.pos _
  have Qp : (0:ℝ) < qv := Nat.cast_pos.mpr qpos
  have N0 : 0 < N := by dsimp [N]; positivity
  have up : 0 < u := prod_pos fun p ph => pow_pos (pr p (ds (mem_erase.mp ph).2)).1.pos _
  have Up : (0:ℝ) < U := Nat.cast_pos.mpr (by omega)
  have ext (p : ℕ) (pp : p.Prime) (pd : p ∣ u) : U < p := by
    obtain ⟨a,ha,pa⟩ := (pp.prime.dvd_finset_prod_iff v).mp pd
    have prA := pr a (ds (mem_erase.mp ha).2)
    have pa' : p ∣ a.1 := pp.dvd_of_dvd_pow pa
    rw [(Nat.prime_dvd_prime_iff_eq pp prA.1).mp pa']
    exact prA.2.1
  have dec (E : Finset (ℕ×ℕ)) (eq : q ∈ E) :
      E.prod v = qv*(E.erase q).prod v := (mul_prod_erase _ _ eq).symm
  have sq (E : Finset (ℕ×ℕ)) (eF : E ∈ F) :
      (qv:ℝ)*(((E.erase q).prod v:ℕ):ℝ)^2 ≤ N := by
    have z := (fam E eF).2.2.2.2
    rw [dec E (fam E eF).2.1,Nat.cast_mul] at z
    apply le_of_mul_le_mul_left _ Qp
    convert z using 1 <;> ring
  have u2 : (qv:ℝ)*(u:ℝ)^2 ≤ N := sq D base
  have h1 (E : Finset (ℕ×ℕ)) (ve : 0 < E.prod v)
      (v2 : (qv:ℝ)*((E.prod v:ℕ):ℝ)^2 ≤ N) :
      1 ≤ N/((qv:ℝ)*(u.lcm (E.prod v):ℕ)) := by
    let x := E.prod v
    have xp : (0:ℝ) < x := Nat.cast_pos.mpr ve
    have ur : (0:ℝ) < u := Nat.cast_pos.mpr up
    have uv : (qv:ℝ)*(u:ℝ)*(x:ℝ) ≤ N := by
      rcases le_total (u:ℝ) x with h|h
      · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h Qp.le) xp.le
        nlinarith only [hh,v2]
      · have hh := mul_le_mul_of_nonneg_left h (show 0≤(qv:ℝ)*u by positivity)
        nlinarith only [hh,u2]
    have den : (0:ℝ) < (qv:ℝ)*(u.lcm x:ℕ) :=
      mul_pos Qp (Nat.cast_pos.mpr (Nat.lcm_pos up ve))
    apply (le_div_iff₀ den).mpr
    rw [one_mul]
    have lc : ((u.lcm x:ℕ):ℝ) ≤ (u:ℝ)*x := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos up ve)
        (Nat.lcm_dvd (dvd_mul_right u x) (dvd_mul_left x u))
    exact (mul_le_mul_of_nonneg_left lc Qp.le).trans (by simpa [mul_assoc] using uv)
  have Z1 : 1 < Z := by
    have e : (2:ℝ) ≤ exp (log (M:ℝ)/(60*(r:ℝ))) :=
      (by linarith only [add_one_le_exp (2:ℝ)] : (2:ℝ) ≤ exp 2).trans (exp_le_exp.mpr room)
    exact Nat.le_floor e
  have sinj : Set.InjOn (fun E : Finset (ℕ×ℕ) => E.erase q) (↑G : Set (Finset (ℕ×ℕ))) := by
    intro E eG F' fG eq
    have e := (fam E (mem_filter.mp eG).1).2.1
    have f := (fam F' (mem_filter.mp fG).1).2.1
    change E.erase q = F'.erase q at eq
    calc
      E = insert q (E.erase q) := (insert_erase e).symm
      _ = insert q (F'.erase q) := congrArg (insert q) eq
      _ = F' := insert_erase f
  have subA : A ⊆ P := (erase_subset _ _).trans ds
  have subB (E : Finset (ℕ×ℕ)) (eB : E∈B) : E ⊆ P := by
    obtain ⟨T,tG,rfl⟩ := mem_image.mp eB
    exact (erase_subset _ _).trans (fam T (mem_filter.mp tG).1).1
  have comp (E : Finset (ℕ×ℕ)) (eB : E∈B) :
      Set.InjOn Prod.fst (↑(A∪E) : Set (ℕ×ℕ)) := by
    obtain ⟨T,tG,rfl⟩ := mem_image.mp eB
    exact (mem_filter.mp tG).2.mono
      (show (↑(A∪T.erase q) : Set (ℕ×ℕ)) ⊆ ↑(D∪T) from union_subset_union (erase_subset _ _) (erase_subset _ _))
  have actual (T : Finset (ℕ×ℕ)) (tG : T ∈ G) :
      cappedActualExactBank s M (h*d) U ∩ cappedActualExactBank s M (h*T.prod v) U =
        cappedActualExactBank s M ((h*d).lcm (h*T.prod v)) U := by
    obtain ⟨tF,tc⟩ := mem_filter.mp tG
    have pr' := fun a ha => pr a (union_subset ds (fam T tF).1 ha)
    rw [capped_actual_atom_bank_pair D T s M h U hp smooth pr' di (fam T tF).2.2.2.1,
      if_pos tc,Nat.lcm_mul_left,
      capped_actual_lcm_atom_products D T (fun a ha => (pr' a ha).1) tc]
  have short (E : Finset (ℕ×ℕ)) (eB : E∈B)
      (hs : N/((qv:ℝ)*(u.lcm (E.prod v):ℕ)) < U) :
      1 ≤ N/((qv:ℝ)*(u.lcm (E.prod v):ℕ)) ∧ ∃ a∈E, Z≤v a := by
    obtain ⟨T,tG,rfl⟩ := mem_image.mp eB
    have tF := (mem_filter.mp tG).1
    have v2 := sq T tF
    have ve : 0 < (T.erase q).prod v :=
      prod_pos (fun p ph => pow_pos (pr p ((fam T tF).1 (mem_erase.mp ph).2)).1.pos _)
    have co := capped_short_common_root_coprime N qv u _ U qpos up ve u2 v2 ext hs
    let x := (T.erase q).prod v
    let W := sqrt (N/qv)
    have xr : (0:ℝ) < x := Nat.cast_pos.mpr ve
    have ur : (0:ℝ) < u := Nat.cast_pos.mpr up
    have wp : 0 < W := sqrt_pos.2 (div_pos N0 Qp)
    have uW : (u:ℝ) ≤ W := le_sqrt_of_sq_le ((le_div_iff₀ Qp).mpr
      (by simpa only [mul_comm] using u2))
    have w2 : W^2 = N/qv := sq_sqrt (div_nonneg N0.le Qp.le)
    have nW : N = (qv:ℝ)*W^2 := by rw [w2]; field_simp [Qp.ne']
    have extV : W/(U:ℝ) < (x:ℝ) := by
      change N/((qv:ℝ)*(u.lcm x:ℕ)) < U at hs
      rw [co.lcm_eq_mul,Nat.cast_mul] at hs
      have hh := (div_lt_iff₀ (show 0<(qv:ℝ)*((u:ℝ)*x) by positivity)).mp hs
      apply (div_lt_iff₀ Up).mpr
      have mul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left uW Qp.le) (show 0≤(x:ℝ)*U by positivity)
      rw [nW] at hh
      have st : (qv:ℝ)*W^2 < (qv:ℝ)*W*((x:ℝ)*U) := by nlinarith only [mul,hh]
      apply lt_of_mul_lt_mul_left (a := (qv:ℝ)*W) _ (by positivity)
      nlinarith only [st]
    have markLarge : exp (log (M:ℝ)/60) < ((T.erase q).prod v:ℕ) :=
      ((le_div_iff₀ Up).mpr scale).trans_lt extV
    have rank : (T.erase q).card ≤ r := (card_le_card (erase_subset _ _)).trans (fam T tF).2.2.1
    exact ⟨h1 _ ve v2,(capped_actual_short_root_large_mark M (T.erase q) r rp rank room markLarge).2.2⟩
  have row := capped_actual_low_rank_exact_bank_row s M h qv U Z P A B mp hp qpos hu Z1
    (fun p ph => ⟨(pr p ph).1,(pr p ph).2.2⟩) subA subB comp ext u2
    (fun E eB => by
      obtain ⟨T,tG,rfl⟩ := mem_image.mp eB
      exact sq T (mem_filter.mp tG).1)
    (fun E eB => by
      obtain ⟨T,tG,rfl⟩ := mem_image.mp eB
      change cappedActualExactBank s M (h*qv*A.prod v) U ∩
          cappedActualExactBank s M (h*qv*(T.erase q).prod v) U =
        cappedActualExactBank s M ((h*qv*A.prod v).lcm (h*qv*(T.erase q).prod v)) U
      rw [Nat.mul_assoc h qv, Nat.mul_assoc h qv, ← dec D dq,
        ← dec T (fam T (mem_filter.mp tG).1).2.1]
      exact actual T tG)
    short
  have zero_other (E : Finset (ℕ×ℕ)) (eF : E∈F) (ng : E∉G) :
      cappedActualExactBank s M (h*d) U ∩ cappedActualExactBank s M (h*E.prod v) U = ∅ := by
    have pr' := fun a ha => pr a (union_subset ds (fam E eF).1 ha)
    rw [capped_actual_atom_bank_pair D E s M h U hp smooth pr' di (fam E eF).2.2.2.1,
      if_neg (fun h => ng (mem_filter.mpr ⟨eF,h⟩))]
  calc
    _ = ∑ E ∈ G, ((cappedActualExactBank s M (h*d) U ∩
        cappedActualExactBank s M (h*E.prod v) U).card:ℝ) := by
      symm
      rw [show G = F.filter (fun E => E∈G) by ext E; simp [G]]
      rw [sum_filter]
      exact sum_congr rfl fun E eF => by
        by_cases h : E∈G
        · rw [if_pos h]
        · rw [if_neg h,zero_other E eF h]; simp
    _ ≤ _ := by
      rw [sum_image (fun _ ha _ hb eq => sinj ha hb eq)] at row
      have eqD : d = qv*A.prod v := dec D dq
      simp only [A, Nat.mul_assoc] at row
      have rhs (E : Finset (ℕ×ℕ)) (eG : E∈G) :
          h*qv*(E.erase q).prod v = h*E.prod v := by
        rw [Nat.mul_assoc,← dec E (fam E (mem_filter.mp eG).1).2.1]
      -- Normalize the two fixed root factors and each varying label.
      convert row using 1
      · apply sum_congr rfl
        intro E eG
        change ((cappedActualExactBank s M (h*d) U ∩ cappedActualExactBank s M (h*E.prod v) U).card:ℝ) =
          ((cappedActualExactBank s M (h*(qv*A.prod v)) U ∩
            cappedActualExactBank s M (h*(qv*(E.erase q).prod v)) U).card:ℝ)
        rw [← eqD,← dec E (fam E (mem_filter.mp eG).1).2.1]
      · rw [eqD,Nat.cast_mul]

end Erdos708


