import Erdos708.IndependentCoverage

namespace Erdos708
open Finset
noncomputable section

def normalizedPair (z a : ℝ) : ℝ := max (z+a-1) 0

def normalizedUnpaidTwo (z a b : ℝ) : ℝ :=
  z-(normalizedPair z a+normalizedPair z b-normalizedPair z a*normalizedPair z b/z)

def normalizedUnpaidThree (z a b c : ℝ) : ℝ :=
  let x := normalizedPair z a
  let y := normalizedPair z b
  let t := normalizedPair z c
  z-(x+y+t-(x*y+x*t+y*t)/z)

private theorem normalized_pair_complement (z a : ℝ) (zp : 0 < z)
    (au : a ≤ 1) :
    normalizedPair z a = z*(1-min ((1-a)/z) 1) := by
  unfold normalizedPair
  by_cases h : (1-a)/z ≤ 1
  · rw [min_eq_left h,max_eq_left (by
      have e := (div_le_iff₀ zp).mp h
      linarith)]
    field_simp [zp.ne']
    <;> ring
  · rw [min_eq_right (le_of_lt (lt_of_not_ge h)),
      max_eq_right (by have e := (lt_div_iff₀ zp).mp (lt_of_not_ge h); linarith)]
    ring

private theorem normalized_complement_bounds (z a : ℝ) (zp : 0 < z)
    (ap : 0 ≤ a) (au : a ≤ 1) :
    0 ≤ min ((1-a)/z) 1 ∧ min ((1-a)/z) 1 ≤ 1 :=
  ⟨le_min (div_nonneg (sub_nonneg.mpr au) zp.le) zero_le_one,min_le_right _ _⟩

theorem normalized_two_unpaid_bounds (z a b : ℝ)
    (zp : 0 ≤ z) (ap : 0 ≤ a) (au : a ≤ 1)
    (bp : 0 ≤ b) (bu : b ≤ 1) :
    0 ≤ normalizedUnpaidTwo z a b ∧
    normalizedUnpaidTwo z a b ≤ z ∧
    normalizedUnpaidTwo z a b ≤ min (1-a) (1-b) := by
  rcases zp.eq_or_lt with zero|pos
  · have e : z=0 := zero.symm
    simp [e,normalizedUnpaidTwo,normalizedPair,
      max_eq_right (sub_nonpos.mpr au),max_eq_right (sub_nonpos.mpr bu),
      le_min (sub_nonneg.mpr au) (sub_nonneg.mpr bu)]
  · let f := min ((1-a)/z) 1
    let g := min ((1-b)/z) 1
    have fp := normalized_complement_bounds z a pos ap au
    have gp := normalized_complement_bounds z b pos bp bu
    have eq : normalizedUnpaidTwo z a b = z*f*g := by
      unfold normalizedUnpaidTwo
      rw [normalized_pair_complement z a pos au,normalized_pair_complement z b pos bu]
      change z-(z*(1-f)+z*(1-g)-z*(1-f)*(z*(1-g))/z) = z*f*g
      field_simp [pos.ne']
      <;> ring
    rw [eq]
    refine ⟨mul_nonneg (mul_nonneg pos.le fp.1) gp.1,?_,signed_two_predecessor_unpaid (1-a) (1-b) z
      (sub_nonneg.mpr au) (sub_nonneg.mpr bu) pos⟩
    calc
      z*f*g ≤ z*f*1 := mul_le_mul_of_nonneg_left gp.2 (mul_nonneg pos.le fp.1)
      _ = z*f := mul_one _
      _ ≤ z*1 := mul_le_mul_of_nonneg_left fp.2 pos.le
      _ = z := mul_one _

theorem normalized_three_unpaid_bounds (z a b c : ℝ)
    (zp : 0 ≤ z) (zu : z ≤ 1) (ap : 0 ≤ a) (au : a ≤ 1)
    (bp : 0 ≤ b) (bu : b ≤ 1) (cp : 0 ≤ c) (cu : c ≤ 1) :
    0 ≤ normalizedUnpaidThree z a b c ∧
    normalizedUnpaidThree z a b c ≤ z ∧
    normalizedUnpaidThree z a b c ≤ max (max (1-a) (1-b)) (a*b) := by
  rcases zp.eq_or_lt with zero|pos
  · have e : z=0 := zero.symm
    have nn : 0 ≤ max (max (1-a) (1-b)) (a*b) :=
      (mul_nonneg ap bp).trans (le_max_right _ _)
    simp [e,normalizedUnpaidThree,normalizedPair,max_eq_right (sub_nonpos.mpr au),
      max_eq_right (sub_nonpos.mpr bu),max_eq_right (sub_nonpos.mpr cu),nn]
  · let f := min ((1-a)/z) 1
    let g := min ((1-b)/z) 1
    let h := min ((1-c)/z) 1
    have fp : 0 ≤ f ∧ f ≤ 1 := normalized_complement_bounds z a pos ap au
    have gp : 0 ≤ g ∧ g ≤ 1 := normalized_complement_bounds z b pos bp bu
    have hp : 0 ≤ h ∧ h ≤ 1 := normalized_complement_bounds z c pos cp cu
    have eq : normalizedUnpaidThree z a b c =
        (z*(1-f)*(1-g))*(1-h)+(z*f*g)*h := by
      unfold normalizedUnpaidThree
      dsimp only
      rw [normalized_pair_complement z a pos au,normalized_pair_complement z b pos bu,
        normalized_pair_complement z c pos cu]
      change z-(z*(1-f)+z*(1-g)+z*(1-h)-
        (z*(1-f)*(z*(1-g))+z*(1-f)*(z*(1-h))+z*(1-g)*(z*(1-h)))/z) = _
      field_simp [pos.ne']
      <;> ring
    have leftPos : 0 ≤ z*(1-f)*(1-g) := mul_nonneg
      (mul_nonneg pos.le (sub_nonneg.mpr fp.2)) (sub_nonneg.mpr gp.2)
    have rightPos : 0 ≤ z*f*g := mul_nonneg (mul_nonneg pos.le fp.1) gp.1
    have leftZ : z*(1-f)*(1-g) ≤ z := by
      calc
        _ ≤ z*(1-f)*1 := mul_le_mul_of_nonneg_left (by linarith [gp.1]) (mul_nonneg pos.le (sub_nonneg.mpr fp.2))
        _ = z*(1-f) := mul_one _
        _ ≤ z*1 := mul_le_mul_of_nonneg_left (by linarith [fp.1]) pos.le
        _ = z := mul_one _
    have rightZ : z*f*g ≤ z := by
      calc
        _ ≤ z*f*1 := mul_le_mul_of_nonneg_left gp.2 (mul_nonneg pos.le fp.1)
        _ = z*f := mul_one _
        _ ≤ z*1 := mul_le_mul_of_nonneg_left fp.2 pos.le
        _ = z := mul_one _
    have fa : 1-f ≤ a := by
      have t : 1-a ≤ (1-a)/z := (le_div_iff₀ pos).mpr (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr zu)])
      have v : 1-a ≤ f := le_min t (by linarith)
      linarith
    have gb : 1-g ≤ b := by
      have t : 1-b ≤ (1-b)/z := (le_div_iff₀ pos).mpr (by
        nlinarith only [mul_nonneg (sub_nonneg.mpr bu) (sub_nonneg.mpr zu)])
      have v : 1-b ≤ g := le_min t (by linarith)
      linarith
    have leftA : z*(1-f)*(1-g) ≤ a*b := by
      calc
        _ = z*((1-f)*(1-g)) := by ring
        _ ≤ z*(a*b) := mul_le_mul_of_nonneg_left
          (mul_le_mul fa gb (sub_nonneg.mpr gp.2) ap) pos.le
        _ ≤ 1*(a*b) := mul_le_mul_of_nonneg_right zu (mul_nonneg ap bp)
        _ = a*b := one_mul _
    have rightA : z*f*g ≤ max (max (1-a) (1-b)) (a*b) :=
      (signed_two_predecessor_unpaid (1-a) (1-b) z (sub_nonneg.mpr au)
        (sub_nonneg.mpr bu) pos).trans ((min_le_left _ _).trans
          ((le_max_left _ _).trans (le_max_left _ _)))
    have mix (U : ℝ) (L : z*(1-f)*(1-g) ≤ U) (R : z*f*g ≤ U) :
        (z*(1-f)*(1-g))*(1-h)+(z*f*g)*h ≤ U := by
      calc
        _ ≤ U*(1-h)+U*h := add_le_add
          (mul_le_mul_of_nonneg_right L (sub_nonneg.mpr hp.2))
          (mul_le_mul_of_nonneg_right R hp.1)
        _ = U := by ring
    rw [eq]
    exact ⟨add_nonneg (mul_nonneg leftPos (sub_nonneg.mpr hp.2)) (mul_nonneg rightPos hp.1),
      mix z leftZ rightZ,mix _ (leftA.trans (le_max_right _ _)) rightA⟩

theorem normalized_four_label_source (a b c z : ℝ) (third : Bool)
    (ap : 0 ≤ a) (au : a ≤ 1) (bp : 0 ≤ b) (bu : b ≤ 1)
    (cp : 0 ≤ c) (cu : c ≤ 1) (zp : 0 ≤ z) (zu : z ≤ 1) :
    let U3 := normalizedUnpaidTwo c a b
    let U4 := if third then normalizedUnpaidThree z a b c else normalizedUnpaidTwo z a b
    let G := normalizedPair b a+(c-U3)+(z-U4)
    0 ≤ G ∧ max (a+b+c+z-2) 0 ≤ G := by
  intro U3 U4 G
  have h3 : 0 ≤ U3 ∧ U3 ≤ c ∧ U3 ≤ min (1-a) (1-b) :=
    normalized_two_unpaid_bounds c a b cp ap au bp bu
  have h4 : 0 ≤ U4 ∧ U4 ≤ z ∧ U4 ≤ max (max (1-a) (1-b)) (a*b) := by
    cases third
    · obtain ⟨p,q,r⟩ := normalized_two_unpaid_bounds z a b zp ap au bp bu
      exact ⟨p,q,r.trans ((min_le_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))⟩
    · exact normalized_three_unpaid_bounds z a b c zp zu ap au bp bu cp cu
  have e : a+b-normalizedPair b a = min (a+b) 1 := by
    unfold normalizedPair
    simp only [min_def,max_def]
    split_ifs <;> linarith
  have bnd := signed_four_label_unpaid_total a b ap au bp bu
  have nn : 0 ≤ G := by
    dsimp only [G]
    exact add_nonneg (add_nonneg (le_max_right _ _) (sub_nonneg.mpr h3.2.1))
      (sub_nonneg.mpr h4.2.1)
  refine ⟨nn,max_le ?_ nn⟩
  dsimp only [G]
  linarith only [e,bnd,h3.2.2,h4.2.2]

theorem four_label_eligible_costs (x1 x2 x3 x4 : ℝ)
    (p1 : 0 ≤ x1) (o12 : x1 ≤ x2) (o23 : x2 ≤ x3) (o34 : x3 ≤ x4)
    (budget : x1+x2+x3+x4 ≤ 1) :
    x2+2*x1 ≤ 1 ∧ x3+2*x1 ≤ 1 ∧ x3+2*x2 ≤ 1 ∧
    x4+2*x1 ≤ 1 ∧ x4+2*x2 ≤ 1 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

end
end Erdos708
