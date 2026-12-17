import Erdos708.CappedActualAdaptive
import Erdos708.CappedActualPredecessor
namespace Erdos708
open Finset
noncomputable section

theorem capped_actual_saturated_hinge (M U b h : ℕ) (z : ℕ → ℝ)
    (um : U ≤ M) (bp : 0 < b) (hd : h ∣ b)
    (clean : ∀ p ∈ primesTo U, ¬p ∣ b/h)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p)
    (sat : 1 ≤ cappedActualLoad U z h) :
    max (cappedActualLoad M z b-1) 0 =
      cappedActualLoad U z h-1+
        (cappedActualExternalAtoms M U b).sum (cappedActualAtomPrice z) := by
  rw [capped_actual_small_external_load M U b z,
    capped_actual_profile_small_load M U b h z um bp hd clean]
  have en : 0 ≤ (cappedActualExternalAtoms M U b).sum (cappedActualAtomPrice z) :=
    sum_nonneg fun u hu => capped_actual_atom_price_nonneg M b z price u (mem_filter.mp hu).1
  rw [max_eq_left (by linarith)]
  ring

theorem capped_actual_huge_atom_price_le_one (M U b q T : ℕ) (z : ℕ → ℝ)
    (qp : 0 < q) (size : q ≤ T*T)
    (divides : ∀ u ∈ cappedActualExternalAtoms M U b, cappedActualAtomValue u ∣ q) :
    ((cappedActualExternalAtoms M U b).filter
      (fun u => T < cappedActualAtomValue u)).sum (cappedActualAtomPrice z) ≤ 1 := by
  classical
  let D := (cappedActualExternalAtoms M U b).filter (fun u => T < cappedActualAtomValue u)
  have hc : D.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu v hv
    have hu' := mem_filter.mp hu
    have hv' := mem_filter.mp hv
    have mu := (mem_cappedActualAtoms M b u).mp (mem_filter.mp hu'.1).1
    have mv := (mem_cappedActualAtoms M b v).mp (mem_filter.mp hv'.1).1
    by_cases e : u.1 = v.1
    · exact Prod.ext e (mu.2.2.symm.trans (e ▸ mv.2.2))
    have co : (cappedActualAtomValue u).Coprime (cappedActualAtomValue v) :=
      Nat.coprime_pow_primes _ _ (mem_filter.mp mu.1).2 (mem_filter.mp mv.1).2 e
    have leq := Nat.le_of_dvd qp (co.mul_dvd_of_dvd_of_dvd
      (divides u hu'.1) (divides v hv'.1))
    have big := Nat.mul_lt_mul_of_pos_left hv'.2 (Nat.zero_lt_of_lt hu'.2)
    have big' := Nat.mul_le_mul_right T hu'.2.le
    omega
  calc
    _ ≤ ∑ _u ∈ D, (1:ℝ) := sum_le_sum fun u _ => min_le_right _ _
    _ = (D.card:ℝ) := by simp
    _ ≤ 1 := by exact_mod_cast hc

theorem capped_actual_external_dvd_smooth_quotient (M U b : ℕ) (bp : 0 < b)
    (hd : cappedAdaptiveSmoothPart U b ∣ b)
    (u : ℕ × ℕ) (hu : u ∈ cappedActualExternalAtoms M U b) :
    cappedActualAtomValue u ∣ b / cappedAdaptiveSmoothPart U b := by
  obtain ⟨mb, ul⟩ := mem_filter.mp hu
  obtain ⟨pM, _, eq⟩ := (mem_cappedActualAtoms M b u).mp mb
  have pp := (mem_filter.mp pM).2
  have nd : ¬ u.1 ∣ cappedAdaptiveSmoothPart U b := by
    intro h
    obtain ⟨p, hp, dvd⟩ := (Prime.dvd_finset_prod_iff pp.prime _).mp h
    have pe := (mem_filter.mp hp).2.eq_one_or_self_of_dvd _ (pp.dvd_of_dvd_pow dvd)
    have pu := mem_range.mp (mem_filter.mp hp).1
    rcases pe with hh | hh
    · exact pp.ne_one hh
    · omega
  apply (pp.coprime_pow_of_not_dvd nd).symm.dvd_of_dvd_mul_right
  rw [Nat.div_mul_cancel hd]
  exact (pp.pow_dvd_iff_le_factorization bp.ne').mpr eq.ge

theorem capped_actual_smooth_dvd (U b : ℕ) (bp : 0 < b) :
    cappedAdaptiveSmoothPart U b ∣ b := by
  let P := primesTo U ∩ b.primeFactors
  have eq : ∏ p ∈ P, p^b.factorization p = cappedAdaptiveSmoothPart U b := by
    unfold cappedAdaptiveSmoothPart
    apply prod_subset inter_subset_left
    intro p hu hn
    have hh : p ∉ b.primeFactors := fun h => hn (mem_inter.mpr ⟨hu,h⟩)
    have hpd : ¬ p ∣ b := fun h => hh (Nat.mem_primeFactors.mpr ⟨(mem_filter.mp hu).2,h,bp.ne'⟩)
    rw [Nat.factorization_eq_zero_of_not_dvd hpd,pow_zero]
  rw [← eq]
  have dp : (∏ p ∈ P, p^b.factorization p) ∣ ∏ p ∈ b.primeFactors, p^b.factorization p :=
    prod_dvd_prod_of_subset P b.primeFactors (fun p : ℕ => p^b.factorization p) inter_subset_right
  exact dp.trans (Nat.factorization_prod_pow_eq_self bp.ne').dvd

/-- §5 (9), finite double count of the actual exact exponents. -/
theorem capped_actual_external_bank_count_sum (A : Finset ℕ) (D : Finset (ℕ × ℕ))
    (M U : ℕ) (z : ℕ → ℝ) :
    (∑ u ∈ D, ((A.filter (fun b => u ∈ cappedActualExternalAtoms M U b)).card:ℝ) *
      cappedActualAtomPrice z u) =
      ∑ b ∈ A, ∑ u ∈ D.filter (fun u => u ∈ cappedActualExternalAtoms M U b),
        cappedActualAtomPrice z u := by
  classical
  calc
    _ = ∑ u ∈ D, ∑ b ∈ A, if u ∈ cappedActualExternalAtoms M U b then
          cappedActualAtomPrice z u else 0 := by
          apply sum_congr rfl
          intro u hu
          rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro b hb
      exact (sum_filter _ _).symm

/-- §5 (9), pointwise bound on a retained saturated source row, with the
one oversized full atom charged separately. -/
theorem capped_actual_saturated_source_row (M U b T : ℕ) (z : ℕ → ℝ)
    (um : U ≤ M) (bp : 0 < b)
    (clean : ∀ p ∈ primesTo U, ¬p ∣ b / cappedAdaptiveSmoothPart U b)
    (size : b / cappedAdaptiveSmoothPart U b ≤ T*T) :
    cappedActualLoad M z b ≤
      (cappedActualLoad U z (cappedAdaptiveSmoothPart U b) - 1) +
        ((cappedActualExternalAtoms M U b).filter
          (fun u => cappedActualAtomValue u ≤ T)).sum (cappedActualAtomPrice z) + 2 := by
  let h := cappedAdaptiveSmoothPart U b
  have hd : h ∣ b := capped_actual_smooth_dvd U b bp
  have qp : 0 < b/h := by
    have e := Nat.div_mul_cancel hd
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,zero_mul] at e
    omega
  have om := capped_actual_huge_atom_price_le_one M U b (b/h) T z qp size
    (capped_actual_external_dvd_smooth_quotient M U b bp hd)
  have ex := capped_actual_small_external_load M U b z
  rw [capped_actual_profile_small_load M U b h z um bp hd clean] at ex
  have split := sum_filter_add_sum_filter_not
    (s := cappedActualExternalAtoms M U b) (p := fun u => cappedActualAtomValue u ≤ T)
    (cappedActualAtomPrice z)
  simp only [not_le] at split
  linarith only [ex,split,om]

/-- §5 (9), sum one exact valuation comparison per retained external
label. The reference error may be supplied by the exact-bank sieve. -/
theorem capped_actual_external_bank_sum_le (A B : Finset ℕ) (D : Finset (ℕ × ℕ))
    (M U : ℕ) (z : ℕ → ℝ) (err : (ℕ × ℕ) → ℝ)
    (price : ∀ p ∈ primesTo M, 0 ≤ z p)
    (labels : ∀ u ∈ D, u.1 ∈ primesTo M)
    (comparison : ∀ u ∈ D,
      ((A.filter (fun b => u ∈ cappedActualExternalAtoms M U b)).card:ℝ) ≤
      ((B.filter (fun b => u ∈ cappedActualExternalAtoms M U b)).card:ℝ) + err u) :
    (∑ b ∈ A, ∑ u ∈ D.filter (fun u => u ∈ cappedActualExternalAtoms M U b),
        cappedActualAtomPrice z u) ≤
      (∑ b ∈ B, (cappedActualExternalAtoms M U b).sum (cappedActualAtomPrice z)) +
        ∑ u ∈ D, err u * cappedActualAtomPrice z u := by
  classical
  rw [← capped_actual_external_bank_count_sum A D M U z]
  calc
    _ ≤ ∑ u ∈ D, (((B.filter (fun b => u ∈ cappedActualExternalAtoms M U b)).card:ℝ) +
          err u) * cappedActualAtomPrice z u := by
          apply sum_le_sum
          intro u hu
          apply mul_le_mul_of_nonneg_right (comparison u hu)
          exact le_min (mul_nonneg (price _ (labels u hu)) (Nat.cast_nonneg _)) (by norm_num)
    _ = (∑ b ∈ B, ∑ u ∈ D.filter (fun u => u ∈ cappedActualExternalAtoms M U b),
        cappedActualAtomPrice z u) + ∑ u ∈ D, err u * cappedActualAtomPrice z u := by
      simp only [add_mul,sum_add_distrib,capped_actual_external_bank_count_sum]
    _ ≤ _ := by
      apply add_le_add_right
      apply sum_le_sum
      intro b hb
      exact sum_le_sum_of_subset_of_nonneg (fun _ hu => (mem_filter.mp hu).2)
        (fun u hu _ => capped_actual_atom_price_nonneg M b z price u (mem_filter.mp hu).1)

theorem capped_actual_exact_full_atom_target (s M h U : ℕ) (u : ℕ × ℕ)
    (hp : 0 < h) (pM : u.1 ∈ primesTo M) (he : 0 < u.2) (hu : U < u.1)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ h → p ≤ U) :
    cappedActualExactBank s M (h*cappedActualAtomValue u) U ⊆
      (cappedActualExactBank s M h U).filter
        (fun b => u ∈ cappedActualExternalAtoms M U b) := by
  intro b hb
  let v := cappedActualAtomValue u
  let k := h*v
  have pp := (mem_filter.mp pM).2
  have vp : 0 < v := pow_pos pp.pos _
  have kp : 0 < k := Nat.mul_pos hp vp
  have hnd : ¬u.1 ∣ h := fun d => (not_le_of_gt hu) (smooth _ pp d)
  have hc : h.Coprime v := pp.coprime_pow_of_not_dvd hnd
  have vk : v ∣ k := Nat.dvd_mul_left v h
  have hk : h ∣ k := Nat.dvd_mul_right h v
  obtain ⟨bw,kb,cop,clean⟩ := mem_filter.mp hb
  change k ∣ b at kb
  change k.Coprime (b/k) at cop
  change ∀ p ∈ primesTo U, ¬p ∣ b/k at clean
  have vv : b/h = (b/k)*v := by
    calc
      _ = ((b/k)*k)/h := congrArg (fun x : ℕ => x/h) (Nat.div_mul_cancel kb).symm
      _ = ((b/k)*v*h)/h := by dsimp [k]; congr 1; ac_rfl
      _ = _ := Nat.mul_div_cancel _ hp
  have hbank : b ∈ cappedActualExactBank s M h U := by
    refine mem_filter.mpr ⟨bw,hk.trans kb,?_,?_⟩
    · rw [vv]
      exact (cop.of_dvd_left hk).mul_right hc
    · intro p pm pd
      rw [vv] at pd
      have pk := (mem_filter.mp pm).2
      rcases pk.dvd_mul.mp pd with pq | pv
      · exact clean p pm pq
      · have pe := pp.eq_one_or_self_of_dvd _ (pk.dvd_of_dvd_pow pv)
        have pu := mem_range.mp (mem_filter.mp pm).1
        rcases pe with hh | hh
        · exact pk.ne_one hh
        · omega
  have pk : u.1 ∣ k := (dvd_pow_self _ he.ne').trans vk
  have root := capped_actual_exact_bank_valuation s M k U b u.1 kp pp pk hb
  have eq : k.factorization u.1 = u.2 := by
    change (h*u.1^u.2).factorization u.1 = u.2
    rw [Nat.factorization_mul hp.ne' (show u.1^u.2 ≠ 0 from vp.ne'),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd,zero_add,Nat.factorization_pow,
      Finsupp.smul_apply,pp.factorization_self,smul_eq_mul,mul_one]
  exact mem_filter.mpr ⟨hbank,mem_filter.mpr
    ⟨(mem_cappedActualAtoms M b u).mpr ⟨pM,he,root.trans eq⟩,hu⟩⟩

theorem capped_actual_exact_full_atom_source (s M h U : ℕ) (u : ℕ × ℕ)
    (hp : 0 < h) (pM : u.1 ∈ primesTo M) (_he : 0 < u.2) (hu : U < u.1)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ h → p ≤ U) :
    (cappedActualExactBank s M h U).filter
        (fun b => u ∈ cappedActualExternalAtoms M U b) ⊆
      cappedActualExactBank s M (h*cappedActualAtomValue u) U := by
  intro b hb
  obtain ⟨hb, atom⟩ := mem_filter.mp hb
  obtain ⟨bw,hd,hcop,hclean⟩ := mem_filter.mp hb
  have be : s < b := (mem_Ioc.mp bw).1
  have bp : 0 < b := by omega
  let v := cappedActualAtomValue u
  let k := h*v
  have pp := (mem_filter.mp pM).2
  have vp : 0 < v := pow_pos pp.pos _
  have kp : 0 < k := Nat.mul_pos hp vp
  have hnd : ¬u.1 ∣ h := fun d => (not_le_of_gt hu) (smooth _ pp d)
  have hc : h.Coprime v := pp.coprime_pow_of_not_dvd hnd
  have ue := ((mem_cappedActualAtoms M b u).mp (mem_filter.mp atom).1).2.2
  have vdvd : v ∣ b := (pp.pow_dvd_iff_le_factorization bp.ne').mpr ue.ge
  have kb : k ∣ b := hc.mul_dvd_of_dvd_of_dvd hd vdvd
  have kv : b/k*v = b/h := by
    calc
      _ = ((b/k)*k)/h := by dsimp [k]; rw [show b/(h*v)*(h*v)=b/(h*v)*v*h by ac_rfl, Nat.mul_div_cancel _ hp]
      _ = _ := congrArg (fun x : ℕ => x/h) (Nat.div_mul_cancel kb)
  have sub : b/k ∣ b/h := ⟨v,kv.symm⟩
  have hcp : h.Coprime (b/k) := hcop.of_dvd_right sub
  have qpos : 0 < b/k := by
    have e := Nat.div_mul_cancel kb
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz,zero_mul] at e
    omega
  have kfact : k.factorization u.1 = u.2 := by
    change (h*u.1^u.2).factorization u.1 = u.2
    rw [Nat.factorization_mul hp.ne' (show u.1^u.2 ≠ 0 from vp.ne'),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnd,zero_add,
      Nat.factorization_pow,Finsupp.smul_apply,pp.factorization_self,smul_eq_mul,mul_one]
  have zero : (b/k).factorization u.1 = 0 := by
    have e := congrArg (fun x : ℕ => x.factorization u.1) (Nat.div_mul_cancel kb)
    change (b/k*k).factorization u.1 = b.factorization u.1 at e
    rw [Nat.factorization_mul qpos.ne' kp.ne',Finsupp.add_apply,kfact,ue] at e
    omega
  have nd : ¬ u.1 ∣ b/k := by
    intro dd
    have := pp.factorization_pos_of_dvd qpos.ne' dd
    omega
  have vcp : v.Coprime (b/k) := (pp.coprime_pow_of_not_dvd nd).symm
  exact mem_filter.mpr ⟨bw,kb,(hcp.symm.mul_right vcp.symm).symm,fun p pm d => hclean p pm (d.trans sub)⟩

/-- §5 (9), the exact bank of h times one full external atom is precisely
the rows of the h-bank having that atom. -/
theorem capped_actual_exact_full_atom_eq (s M h U : ℕ) (u : ℕ × ℕ)
    (hp : 0 < h) (pM : u.1 ∈ primesTo M) (he : 0 < u.2) (hu : U < u.1)
    (smooth : ∀ p : ℕ, p.Prime → p ∣ h → p ≤ U) :
    cappedActualExactBank s M (h*cappedActualAtomValue u) U =
      (cappedActualExactBank s M h U).filter
        (fun b => u ∈ cappedActualExternalAtoms M U b) :=
  Finset.Subset.antisymm
    (capped_actual_exact_full_atom_target s M h U u hp pM he hu smooth)
    (capped_actual_exact_full_atom_source s M h U u hp pM he hu smooth)

/-- §5 (9), finite saturated-profile payment after comparing the counts
in its base bank and its retained one-atom banks. -/
theorem capped_actual_saturated_profile_payment
    (A B : Finset ℕ) (D : Finset (ℕ × ℕ)) (M U h T : ℕ) (z : ℕ → ℝ)
    (um : U ≤ M) (price : ∀ p ∈ primesTo M, 0 ≤ z p)
    (sat : 1 ≤ cappedActualLoad U z h)
    (source : ∀ b ∈ A, 0 < b ∧ cappedAdaptiveSmoothPart U b = h ∧
      (∀ p ∈ primesTo U, ¬p ∣ b/h) ∧ b/h ≤ T*T)
    (target : ∀ b ∈ B, 0 < b ∧ h ∣ b ∧ ∀ p ∈ primesTo U, ¬p ∣ b/h)
    (all : ∀ b ∈ A, ∀ u ∈ cappedActualExternalAtoms M U b, cappedActualAtomValue u ≤ T → u ∈ D)
    (labels : ∀ u ∈ D, u.1 ∈ primesTo M)
    (baseErr : ℝ) (err : (ℕ × ℕ) → ℝ)
    (base : (A.card:ℝ) ≤ (B.card:ℝ) + baseErr)
    (comparison : ∀ u ∈ D,
      ((A.filter (fun b => u ∈ cappedActualExternalAtoms M U b)).card:ℝ) ≤
      ((B.filter (fun b => u ∈ cappedActualExternalAtoms M U b)).card:ℝ) + err u) :
    (∑ b ∈ A, cappedActualLoad M z b) - (∑ b ∈ B, max (cappedActualLoad M z b-1) 0) ≤
      2*A.card + baseErr * (cappedActualLoad U z h-1) +
        ∑ u ∈ D, err u * cappedActualAtomPrice z u := by
  classical
  let r := cappedActualLoad U z h-1
  let extPrice (b : ℕ) := (cappedActualExternalAtoms M U b).sum (cappedActualAtomPrice z)
  let kept (b : ℕ) := ∑ u ∈ D.filter (fun u => u ∈ cappedActualExternalAtoms M U b),
        cappedActualAtomPrice z u
  have sourceRow (b : ℕ) (hb : b ∈ A) : cappedActualLoad M z b ≤ r + kept b + 2 := by
    obtain ⟨bp,he,clean,size⟩ := source b hb
    have row := capped_actual_saturated_source_row M U b T z um bp
      (by rw [he]; exact clean) (by rwa [he])
    rw [he] at row
    have subset : (cappedActualExternalAtoms M U b).filter
          (fun u => cappedActualAtomValue u ≤ T) ⊆
          D.filter (fun u => u ∈ cappedActualExternalAtoms M U b) := by
      intro u hu
      exact mem_filter.mpr ⟨all b hb u (mem_filter.mp hu).1 (mem_filter.mp hu).2,
        (mem_filter.mp hu).1⟩
    have cost : _ ≤ kept b := sum_le_sum_of_subset_of_nonneg subset
      (fun u hu _ => capped_actual_atom_price_nonneg M b z price u (mem_filter.mp (mem_filter.mp hu).2).1)
    change cappedActualLoad M z b ≤ r + (∑ u ∈ (cappedActualExternalAtoms M U b).filter
      (fun u => cappedActualAtomValue u ≤ T), cappedActualAtomPrice z u) + 2 at row
    linarith only [row,cost]
  have targetSum : (∑ b ∈ B, max (cappedActualLoad M z b-1) 0) =
      (B.card:ℝ)*r + ∑ b ∈ B, extPrice b := by
    calc
      _ = ∑ b ∈ B, (r + extPrice b) := by
        apply sum_congr rfl
        intro b hb
        obtain ⟨bp,hd,clean⟩ := target b hb
        exact capped_actual_saturated_hinge M U b h z um bp hd clean price sat
      _ = _ := by rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  have hs := sum_le_sum (s := A) sourceRow
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at hs
  have hbase := mul_le_mul_of_nonneg_right base (show 0 ≤ r from sub_nonneg.mpr sat)
  have hext := capped_actual_external_bank_sum_le A B D M U z err price labels comparison
  change (∑ b ∈ A, kept b) ≤ (∑ b ∈ B, extPrice b) +
      ∑ u ∈ D, err u * cappedActualAtomPrice z u at hext
  change _ ≤ 2*(A.card:ℝ) + baseErr*r + _
  rw [targetSum]
  linarith only [hs,hbase,hext]
end
end Erdos708
