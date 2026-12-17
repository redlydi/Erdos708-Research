import Erdos708.GroupCompositeRepair
import Mathlib.Data.Finset.Max

namespace Erdos708
open Finset

private theorem coprime_fibre_product_dvd {ι : Type*} (S : Finset ι)
    (label : ι → ℕ) (b : ℕ)
    (dvd : ∀ i ∈ S, label i ∣ b)
    (cp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (label i).Coprime (label j)) :
    (∏ i ∈ S, label i) ∣ b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have rest := ih (fun j hj => dvd j (mem_insert_of_mem hj))
      (fun j hj k hk ne => cp j (mem_insert_of_mem hj) k (mem_insert_of_mem hk) ne)
    have c : (label i).Coprime (∏ j ∈ S, label j) :=
      Nat.coprime_prod_right_iff.mpr (fun j hj =>
        cp i (mem_insert_self ..) j (mem_insert_of_mem hj)
          (fun eq => hi (eq.symm ▸ hj)))
    rw [prod_insert hi, ← c.lcm_eq_mul]
    exact Nat.lcm_dvd (dvd i (mem_insert_self ..)) rest


set_option maxHeartbeats 1800000 in
/-- Theorem A, final counting step. Each occupied point pays every
pairwise-coprime core and the smallest first prime in its fibre.
The other first primes and the last primes are paid separately. -/
theorem tau_le_four_prime_core_assignment (A : Finset ℕ) (s M a₀ b₀ : ℕ)
    (p q r t point : ℕ→ℕ) (ha₀ : a₀∈A)
    (bounds : ∀ a∈A,0<a ∧ a≤M)
    (factors : ∀ a∈A,a=(p a*(q a*r a))*t a)
    (primes : ∀ a∈A,(p a).Prime ∧ (q a).Prime ∧ (r a).Prime ∧ (t a).Prime)
    (order : ∀ a∈A,p a<q a ∧ q a<r a ∧ r a<t a)
    (reserve : b₀∈window s M) (rdvd : a₀∣b₀)
    (place : ∀ a∈A.erase a₀,point a∈window s M ∧ point a≠b₀ ∧
      p a*(q a*r a)∣point a)
    (cp : ∀ a∈A.erase a₀,∀ b∈A.erase a₀,a≠b→point a=point b→
      (q a*r a).Coprime (q b*r b)) :
    tau A (window s M) ≤ 2*A.card-1 := by
  classical
  let S := A.erase a₀
  let K := S.image point
  let F := insert b₀ K
  let core := fun a=>q a*r a
  have fresh : b₀∉K := by
    intro hb
    obtain ⟨a,ha,eq⟩ := mem_image.mp hb
    exact (place a ha).2.1 eq
  have sub : F⊆window s M := by
    apply insert_subset reserve
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact (place a ha).1
  have choice (b : ℕ) : ∃ a : ℕ,b∈K→
      a∈S ∧ point a=b ∧ ∀ i∈S,point i=b→p a≤p i := by
    by_cases hb : b∈K
    · let G := S.filter (fun a=>point a=b)
      have gn : G.Nonempty := by
        obtain ⟨a,ha,eq⟩ := mem_image.mp hb
        exact ⟨a,mem_filter.mpr ⟨ha,eq⟩⟩
      obtain ⟨a,ha,least⟩ := exists_min_image G p gn
      exact ⟨a,fun _=>⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2,
        fun i hi eq=>least i (mem_filter.mpr ⟨hi,eq⟩)⟩⟩
    · exact ⟨0,fun h=>(hb h).elim⟩
  choose rep hr using choice
  let R := K.image rep
  have rs : R⊆S := by
    intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    exact (hr b hb).1
  have rc : R.card=K.card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    rw [← (hr a ha).2.1,← (hr b hb).2.1,eq]
  have minp (i j : ℕ) (hi : i∈R) (hj : j∈S) (eq : point i=point j) :
      p i≤p j := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    exact (hr b hb).2.2 j hj (eq.symm.trans (hr b hb).2.1)
  have unique (i j : ℕ) (hi : i∈R) (hj : j∈R) (eq : point i=point j) : i=j := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    rw [(hr a ha).2.1,(hr b hb).2.1] at eq
    rw [eq]
  have cross (i j : ℕ) (hi : i∈R) (hj : j∈S) (eq : point i=point j) :
      (p i).Coprime (core j) := by
    have ip := (primes i (mem_of_mem_erase (rs hi))).1
    have jp := primes j (mem_of_mem_erase hj)
    have le := minp i j hi hj eq
    have ord := order j (mem_of_mem_erase hj)
    apply ip.coprime_iff_not_dvd.mpr
    intro h
    rcases ip.dvd_mul.mp h with h|h
    · have e := (Nat.prime_dvd_prime_iff_eq ip jp.2.1).mp h
      omega
    · have e := (Nat.prime_dvd_prime_iff_eq ip jp.2.2.1).mp h
      omega
  let lab := fun a=>if a∈R then p a*core a else core a
  have lcd (a : ℕ) (ha : a∈S) : lab a∣point a := by
    by_cases h : a∈R
    · simpa [lab,h,core] using (place a ha).2.2
    · rw [show lab a=core a by simp [lab,h]]
      exact (dvd_mul_left (core a) (p a)).trans (place a ha).2.2
  have lcp (i j : ℕ) (hi : i∈S) (hj : j∈S) (ne : i≠j)
      (eq : point i=point j) : (lab i).Coprime (lab j) := by
    have h : (core i).Coprime (core j) := cp i hi j hj ne eq
    by_cases ir : i∈R <;> by_cases jr : j∈R
    · exact (ne (unique i j ir jr eq)).elim
    · simpa only [lab,if_pos ir,if_neg jr,Nat.coprime_mul_iff_left] using
        And.intro (cross i j ir hj eq) h
    · simpa only [lab,if_neg ir,if_pos jr,Nat.coprime_mul_iff_right] using
        And.intro (cross j i jr hi eq.symm).symm h
    · simpa [lab,ir,jr,core] using h
  let head := fun b=>if b=b₀ then a₀ else (S.filter (fun a=>point a=b)).prod lab
  have hd (b : ℕ) (hb : b∈F) : head b∣b := by
    by_cases e : b=b₀
    · subst b
      simpa [head] using rdvd
    · simp only [head,if_neg e]
      apply coprime_fibre_product_dvd
      · intro i hi
        exact (mem_filter.mp hi).2 ▸ lcd i (mem_filter.mp hi).1
      · intro i hi j hj ne
        exact lcp i j (mem_filter.mp hi).1 (mem_filter.mp hj).1 ne
          ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  let P := (S\R).toList.map p ++ S.toList.map t
  have pPrime (v : ℕ) (hv : v∈P) : v.Prime := by
    rcases List.mem_append.mp hv with h|h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact (primes a (mem_of_mem_erase (mem_sdiff.mp (mem_toList.mp ha)).1)).1
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      exact (primes a (mem_of_mem_erase (mem_toList.mp ha))).2.2.2
  have pp : P.prod=(S\R).prod p * S.prod t := by
    rw [show P=(S\R).toList.map p ++ S.toList.map t by rfl,
      List.prod_append,prod_map_toList,prod_map_toList]
  have lp : S.prod lab=R.prod p * S.prod core := by
    calc
      _ = ∏ i∈S,(if i∈R then p i else 1)*core i := by
        apply prod_congr rfl
        intro i hi
        by_cases h : i∈R <;> simp [lab,h]
      _ = _ := by
        rw [prod_mul_distrib,← prod_filter]
        have e : S.filter (fun i=>i∈R)=R := by
          ext i
          exact mem_filter.trans ⟨fun h=>h.2,fun h=>⟨rs h,h⟩⟩
        rw [e]
  have parts : R.prod p * (S\R).prod p=S.prod p := by
    rw [← prod_union disjoint_sdiff,union_sdiff_of_subset rs]
  have gp : K.prod head=S.prod lab := by
    calc
      _ = ∏ b∈K,(S.filter (fun a=>point a=b)).prod lab := by
        apply prod_congr rfl
        intro b hb
        have ne : b≠b₀ := fun e=>fresh (e ▸ hb)
        simp [head,ne]
      _ = _ := prod_fiberwise_of_maps_to (s:=S) (t:=K) (g:=point)
        (fun a ha=>mem_image_of_mem point ha) lab
  have fp : F.prod head=a₀*S.prod lab := by
    calc
      _ = head b₀ * K.prod head := prod_insert fresh
      _ = _ := by rw [show head b₀=a₀ by simp [head],gp]
  have source : A.prod id=(F.prod head)*P.prod := by
    rw [fp,lp,pp]
    calc
      _ = a₀*S.prod id := (mul_prod_erase A id ha₀).symm
      _ = a₀*((S.prod p*S.prod core)*S.prod t) := by
        congr 1
        rw [← prod_mul_distrib,← prod_mul_distrib]
        apply prod_congr rfl
        intro a ha
        exact factors a (mem_of_mem_erase ha)
      _ = _ := by rw [← parts]; ac_rfl
  have plen : P.length=(S\R).card+S.card := by simp [P]
  have sc : S.card=A.card-1 := card_erase_of_mem ha₀
  have fc : F.card=K.card+1 := card_insert_of_not_mem fresh
  have count := card_sdiff_add_card_eq_card rs
  have ap := card_pos.mpr (show A.Nonempty from ⟨a₀,ha₀⟩)
  apply tau_le_group_composite_repair A F s M head (fun _=>[]) P bounds sub hd
  · simp
  · simpa only [List.prod_nil,mul_one] using source.dvd
  · simp only [List.length_nil,sum_const_zero,add_zero,plen]
    omega
  · exact pPrime
  · simp [groupRepairFactors]

end Erdos708
