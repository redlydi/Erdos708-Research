import Erdos708.SignedWindow
import Erdos708.LowerGrowthCriterion

namespace Erdos708
open Finset

/-- The charge for a prime at a point is the number of retained labels
having that prime at that point, minus one (truncated at zero). -/
def localPrimeRepeat {ι : Type*} (K : Finset ι) (label point : ι → ℕ)
    (b p : ℕ) : ℕ :=
  (K.filter (fun i => point i = b ∧ p ∣ label i)).card - 1

/-- Repair all missing prime-power levels simultaneously, charging the
repeated prime incidences rather than deleting the conflicting slots.
This holds even without the exact-list assumption. -/
theorem H_le_joint_incidence_repair {ι : Type*} [DecidableEq ι] (A : Finset ℕ) (s M : ℕ)
    (bounds : ∀ a ∈ A, 0 < a ∧ a ≤ M)
    (S K : Finset ι) (row label point : ι → ℕ)
    (owns : ∀ a ∈ A, ∀ p : ℕ, p.Prime → ∀ j : ℕ, 0 < j → p^j ∣ a →
      ∃ i ∈ S, row i = a ∧ p^j ∣ label i)
    (place : ∀ i ∈ K, point i ∈ window s M ∧ label i ∣ point i)
    (labelpos : ∀ i ∈ S, 0 < label i) :
    H M A (window s M) ≤ (K.image point).card +
      (∑ i ∈ S \ K, (label i).primeFactors.card) +
      ∑ b ∈ K.image point, ∑ p ∈ primesTo M, localPrimeRepeat K label point b p := by
  classical
  let F := K.image point
  let R := S \ K
  let D := fun p => ∑ b ∈ F, localPrimeRepeat K label point b p
  have inside : F ⊆ window s M := by
    intro b hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
    exact (place i hi).1
  have budget (p : ℕ) (hp : p.Prime) (j : ℕ) (hj : 0 < j) :
      countLevel A (p^j) ≤ countLevel F (p^j) +
        (R.filter (fun i => p ∣ label i)).card + D p := by
    let L := K.filter (fun i => p^j ∣ label i)
    let T := R.filter (fun i => p ∣ label i)
    let X := L.image point
    have owner (a : {a // a ∈ A.filter (p^j ∣ ·)}) :
        ∃ i ∈ (L ∪ T), row i = a.val := by
      obtain ⟨mem,div⟩ := mem_filter.mp a.property
      obtain ⟨i,hi,eq,d⟩ := owns a.val mem p hp j hj div
      refine ⟨i,mem_union.mpr ?_,eq⟩
      by_cases kept : i ∈ K
      · exact Or.inl (mem_filter.mpr ⟨kept,d⟩)
      · exact Or.inr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,kept⟩,
          (dvd_pow_self p hj.ne').trans d⟩)
    have xf : X ⊆ F := image_subset_image (filter_subset _ _)
    have xlevel : X.card ≤ countLevel F (p^j) := by
      apply card_le_card
      intro b hb
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hb
      obtain ⟨ik,d⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_image.mpr ⟨i,ik,rfl⟩,d.trans (place i ik).2⟩
    have part := sum_fiberwise_of_maps_to (s := L) (t := X)
      (g := point) (fun i hi => mem_image_of_mem point hi) (fun _ => (1:ℕ))
    simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at part
    change (∑ b ∈ X,(L.filter (fun i => point i=b)).card)=L.card at part
    have each (b : ℕ) (hb : b∈X) :
        (L.filter (fun i=>point i=b)).card≤1+localPrimeRepeat K label point b p := by
      have inc : L.filter (fun i=>point i=b) ⊆
          K.filter (fun i=>point i=b ∧ p∣label i) := by
        intro i hi
        obtain ⟨hL,e⟩ := mem_filter.mp hi
        obtain ⟨hk,d⟩ := mem_filter.mp hL
        exact mem_filter.mpr ⟨hk,e,(dvd_pow_self p hj.ne').trans d⟩
      have le := card_le_card inc
      unfold localPrimeRepeat
      omega
    have leL : L.card≤X.card+D p := by
      calc
        _ = ∑ b∈X,(L.filter (fun i=>point i=b)).card := part.symm
        _ ≤ ∑ b∈X,(1+localPrimeRepeat K label point b p) := sum_le_sum each
        _ = X.card + ∑ b∈X,localPrimeRepeat K label point b p := by simp [sum_add_distrib]
        _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset_of_nonneg xf (fun _ _ _=>Nat.zero_le _)) _
    choose f fmem feq using owner
    have routed : countLevel A (p^j) ≤ (L ∪ T).card := by
      have h := card_le_card_of_injOn (s := (A.filter (p^j ∣ ·)).attach) f
        (fun a _ => fmem a) (fun a _ b _ eq =>
          Subtype.ext ((feq a).symm.trans ((congrArg row eq).trans (feq b))))
      simpa only [card_attach] using h
    have h := routed.trans (card_union_le _ _)
    change countLevel A (p^j)≤L.card+T.card at h
    change countLevel A (p^j)≤countLevel F (p^j)+T.card+D p
    omega
  have omitted : (∑ p ∈ primesTo M,(R.filter (fun i=>p∣label i)).card) ≤
      ∑ i∈R,(label i).primeFactors.card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_le_sum
    intro i hi
    rw [← card_filter]
    apply card_le_card
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp (mem_filter.mp hp).1).2,
      (mem_filter.mp hp).2,(labelpos i (mem_sdiff.mp hi).1).ne'⟩
  have cost : (∑ p ∈ primesTo M,
       (exponentsTo M p).sup (fun j => countLevel A (p^j)-countLevel F (p^j))) ≤
       (∑ i∈R,(label i).primeFactors.card)+∑ p∈primesTo M,D p := by
    have h : (∑ p∈primesTo M,
       (exponentsTo M p).sup (fun j=>countLevel A (p^j)-countLevel F (p^j))) ≤
        ∑ p∈primesTo M,((R.filter (fun i=>p∣label i)).card+D p) := by
      apply sum_le_sum
      intro p hp
      apply Finset.sup_le
      intro j hj
      have h := budget p (mem_filter.mp hp).2 j (mem_Icc.mp (mem_filter.mp hj).1).1
      omega
    rw [sum_add_distrib] at h
    exact h.trans (Nat.add_le_add_right omitted _)
  rw [H_deficit_formula A M s bounds]
  apply le_trans (b := F.card + ∑ p ∈ primesTo M,
    (exponentsTo M p).sup (fun j => countLevel A (p^j)-countLevel F (p^j)))
  · exact Nat.sInf_le ⟨F,inside,rfl⟩
  · have h := Nat.add_le_add_left cost F.card
    dsimp [D] at h
    rw [sum_comm (s:=primesTo M) (t:=F)] at h
    simpa [F,R,add_assoc] using h

set_option maxHeartbeats 800000 in
/-- The signed correction in §7, summed over the actual occupied points
of an arbitrary retained assignment, with the genuine covering cost
on the left. Omitted mixed slots are charged by the rank cap. -/
theorem H_le_signed_joint_correction {A : Finset ℕ} {M W : ℕ}
    (slots : ExtractedSlots A M W) (s r : ℕ)
    (bounds : ∀ a∈A,0<a ∧ a≤M)
    (K : Finset Slot) (point : Slot → ℕ)
    (sub : K⊆A ×ˢ (univ : Finset Bool))
    (place : ∀ i∈K,point i∈window s M ∧ slotLabel slots i∣point i)
    (rank : ∀ i∈A ×ˢ (univ : Finset Bool),(slotLabel slots i).primeFactors.card≤r) :
    (H M A (window s M):ℝ) ≤ 2*(A.card:ℝ) +
      (((A ×ˢ (univ : Finset Bool) \ K).filter
        (fun i=>2≤(slotLabel slots i).primeFactors.card)).card:ℝ)*r +
      ∑ b∈K.image point, ((∑ p∈primesTo M,(localPrimeRepeat K (slotLabel slots) point b p:ℝ)) -
        (((K.filter (fun i=>point i=b)).card:ℝ)-1)) := by
  classical
  let S := A ×ˢ (univ : Finset Bool)
  let label := slotLabel slots
  let F := K.image point
  let R := S \ K
  let B := R.filter (fun i=>2≤(label i).primeFactors.card)
  have pos (i : Slot) (hi : i∈S) : 0<label i := by
    have row := (mem_product.mp hi).1
    exact Nat.pos_of_dvd_of_pos (slotLabel_unitary slots i row (bounds i.1 row).1).1
      (bounds i.1 row).1
  have base := H_le_joint_incidence_repair A s M bounds S K Prod.fst label point
    (fun a ha p hp j hj hd=>extracted_slots_own_levels slots bounds a ha p j hp hj hd) place pos
  have charge : (∑ i∈R,(label i).primeFactors.card)≤R.card+B.card*r := by
    have each (i : Slot) (hi : i∈R) :
        (label i).primeFactors.card≤1+(if 2≤(label i).primeFactors.card then r else 0) := by
      split
      · exact (rank i (mem_sdiff.mp hi).1).trans (Nat.le_add_left _ _)
      · omega
    calc
      _ ≤ ∑ i∈R,(1+if 2≤(label i).primeFactors.card then r else 0) := sum_le_sum each
      _ = _ := by rw [sum_add_distrib,← sum_filter]; simp [B]
  have size : R.card+K.card=2*A.card := by
    change (S \ K).card+K.card=_
    rw [card_sdiff_add_card_eq_card sub]
    simp [S,Nat.mul_comm]
  have part := sum_fiberwise_of_maps_to (s:=K) (t:=F)
    (g:=point) (fun i hi=>mem_image_of_mem point hi) (fun _ => (1:ℕ))
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at part
  change (∑ b∈F,(K.filter (fun i=>point i=b)).card)=K.card at part
  have partr : (∑ b∈F,((K.filter (fun i=>point i=b)).card:ℝ))=K.card := by
    exact_mod_cast part
  have sr : (R.card:ℝ)+K.card=2*(A.card:ℝ) := by exact_mod_cast size
  have bound : (H M A (window s M):ℝ) ≤ F.card +
      ((R.card:ℝ)+(B.card:ℝ)*r) +
      ∑ b∈F,∑ p∈primesTo M,(localPrimeRepeat K label point b p:ℝ) := by
    have h := base.trans (Nat.add_le_add_right (Nat.add_le_add_left charge F.card) _)
    exact_mod_cast h
  change _ ≤ 2*(A.card:ℝ)+(B.card:ℝ)*r +
    ∑ b∈F, ((∑ p∈primesTo M,(localPrimeRepeat K label point b p:ℝ)) -
      (((K.filter (fun i=>point i=b)).card:ℝ)-1))
  rw [sum_sub_distrib,sum_sub_distrib,partr,sum_const,nsmul_eq_mul,mul_one]
  linarith only [bound,sr]


/-- The lower-growth residual estimate also applies to every integer
window by using a positive translated representative, with the actual
collision sum at that representative. -/
theorem signedH_lower_growth_asymptotic (ε : ℝ) (eps : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (A : Finset ℕ) (M : ℕ) (x : ℤ),
      N ≤ A.card →
      (∀ a ∈ A, 0 < a ∧ a ≤ M) →
      (A.card : ℝ)^(1+ε) ≤ M →
      ((signedH M A (signedWindow x M) : ℝ) ≤ 2*A.card) ∨
      ∃ s W : ℕ, ∃ slots : ExtractedSlots A M W,
        ∃ U ⊆ (A ×ˢ (univ : Finset Bool)).filter
          (fun i => 2≤(slotLabel slots i).primeFactors.card),
          (∀ h, (U.filter (fun i=>slotLabel slots i=h)).card≤(exactList s M h).card) ∧
          (signedH M A (signedWindow x M) : ℝ) ≤
            2*A.card + 336*(A.card : ℝ)^(1-c) +
              2*longCollisionMass slots s U * (Nat.log 2 M : ℝ) := by
  obtain ⟨c,cp,N,h⟩ := H_lower_growth_asymptotic ε eps
  refine ⟨c,cp,N,?_⟩
  intro A M x size bounds large
  obtain ⟨s,hs⟩ := signedH_le_positive_window A M x bounds
  have hsr : (signedH M A (signedWindow x M):ℝ) ≤ H M A (window s M) := by
    exact_mod_cast hs
  rcases h A M s size bounds large with small | ⟨W,slots,U,us,fits,est⟩
  · exact Or.inl (hsr.trans small)
  · exact Or.inr ⟨s,W,slots,U,us,fits,hsr.trans est⟩

end Erdos708
