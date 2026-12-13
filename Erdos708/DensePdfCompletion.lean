import Erdos708.FiniteCompensation
import Erdos708.DenseGap

namespace Erdos708
open Finset
noncomputable section

def densePdfEnvelope (v : ℝ) : ℝ :=
  1/2+(v+v^2)/4-(217/1000:ℝ)/2*(v-406/1000)^2-max (v-1) 0/2

def densePdfThirdEnvelope (v : ℝ) : ℝ :=
  ((v+v^2+(49/20:ℝ)^2/3)/2-(217/1000:ℝ)*(v-406/1000)^2-
    (49/20-1)*max (v-1) 0)/(49/20)

theorem dense_pdf_cauchy_linear (v : ℝ) (vp : 0 ≤ v) :
    Real.sqrt ((v+v^2)/2) ≤ (3*v+1)/4 := by
  apply (Real.sqrt_le_iff).2
  constructor
  · linarith
  · nlinarith only [sq_nonneg (v-1)]

theorem dense_pdf_concentration_interval (v F e : ℝ)
    (fe : (1951/2000:ℝ) ≤ F) (fv : F ≤ v) (ee : e ≤ 1/4000)
    (upper : F ≤ (3*v+1)/4-max (v-1) 0+e) :
    (975/1000:ℝ) ≤ v ∧ v ≤ 1099/1000 := by
  constructor
  · linarith
  · have h := le_max_left (v-1) (0:ℝ)
    linarith

theorem dense_pdf_cubic_mass (r a : ℝ)
    (ap : 0 ≤ a) (ar : a ≤ r) (au : a ≤ 693/1000) (ru : r ≤ 1099/1000) :
    (384/1000:ℝ)*a^2 ≤ r^2/2-r^3/6 := by
  have rp : 0 ≤ r := ap.trans ar
  have t1 : 0 ≤ r*(3-r-a) := mul_nonneg rp (by linarith)
  have t2 : 0 ≤ a*(3-a) := mul_nonneg ap (by linarith)
  have mono : a^2/2-a^3/6 ≤ r^2/2-r^3/6 := by
    have e := mul_nonneg (sub_nonneg.mpr ar) (add_nonneg t1 t2)
    nlinarith only [e]
  have e := mul_nonneg (sq_nonneg a) (show 0 ≤ (696/1000:ℝ)-a by linarith)
  exact (show (384/1000:ℝ)*a^2 ≤ a^2/2-a^3/6 by nlinarith only [e]).trans mono

theorem dense_pdf_mass_square (a l : ℝ) (ap : 0 ≤ a) (lp : 0 ≤ l) :
    (384/1000:ℝ)*(max (a-l) 0)^2+l^2/2 ≥ (217/1000:ℝ)*a^2 := by
  by_cases h : l ≤ a
  · rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith only [sq_nonneg (l-(768/1768:ℝ)*a),sq_nonneg a]
  · rw [max_eq_right (by linarith : a-l ≤ 0)]
    have e := mul_nonneg (show 0 ≤ l-a by linarith) (add_nonneg lp ap)
    nlinarith only [e,sq_nonneg a]

theorem dense_pdf_joint_density_bound (v r l D Ds T SA P F α lam e : ℝ)
    (vl : 406/1000 ≤ v) (vu : v ≤ 1099/1000)
    (lp : 0 ≤ l) (ru : r ≤ 1099/1000)
    (mass : v-406/1000-l ≤ r) (rp : 0 ≤ r)
    (lam1 : 1 ≤ lam) (eq : F = SA-P)
    (moment : T+D ≤ v+v^2-2*lam*SA+lam^2*α)
    (diag : Ds+l^2 ≤ D)
    (penalty : r^2/2-r^3/6-(Ds+T)/2-e ≤ P)
    (first : F ≤ SA-max (v-1) 0+e) :
    lam*F ≤ (v+v^2+lam^2*α)/2-(217/1000:ℝ)*(v-406/1000)^2-
      (lam-1)*max (v-1) 0+lam*e := by
  let a := max (v-406/1000-l) 0
  have ap : 0 ≤ a := le_max_right _ _
  have ar : a ≤ r := max_le mass rp
  have au : a ≤ 693/1000 := max_le (by linarith) (by norm_num)
  have c := dense_pdf_cubic_mass r a ap ar au ru
  have sq := dense_pdf_mass_square (v-406/1000) l (by linarith) lp
  change (217/1000:ℝ)*(v-406/1000)^2 ≤ (384/1000:ℝ)*a^2+l^2/2 at sq
  have b := mul_le_mul_of_nonneg_left first (sub_nonneg.mpr lam1)
  nlinarith only [moment,diag,penalty,c,sq,b,eq]

theorem dense_pdf_half_density_envelope (v : ℝ)
    (lo : 975/1000 ≤ v) (hi : v ≤ 1099/1000) :
    densePdfEnvelope v ≤ (1950186467/2000000000:ℝ) := by
  unfold densePdfEnvelope
  by_cases h : v ≤ 1
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have e := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤
      (283/2000:ℝ)*(v+1)+1/4+(217/1000:ℝ)*(406/1000) by linarith)
    nlinarith only [e]
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    have e := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤
      (283/2000:ℝ)*(v+1099/1000)+1/4+(217/1000:ℝ)*(406/1000)-1/2 by linarith)
    nlinarith only [e]

theorem dense_pdf_actual_density_envelope (v : ℝ)
    (lo : 949/1000 ≤ v) (hi : v ≤ 1093/1000) :
    densePdfEnvelope v-1/2 ≤ (948407227/2000000000:ℝ) := by
  unfold densePdfEnvelope
  by_cases h : v ≤ 1
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have e := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤
      (283/2000:ℝ)*(v+1)+1/4+(217/1000:ℝ)*(406/1000) by linarith)
    nlinarith only [e]
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    have e := mul_nonneg (sub_nonneg.mpr hi) (show 0 ≤
      (283/2000:ℝ)*(v+1093/1000)+1/4+(217/1000:ℝ)*(406/1000)-1/2 by linarith)
    nlinarith only [e]

theorem dense_pdf_third_density_envelope (v : ℝ)
    (lo : 786/1000 ≤ v) (hi : v ≤ 108/100) :
    densePdfThirdEnvelope v ≤ (1442888441/1837500000:ℝ) := by
  unfold densePdfThirdEnvelope
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<49/20)).mpr
  by_cases h : v ≤ 1
  · rw [max_eq_right (sub_nonpos.mpr h)]
    have e := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤
      (283/1000:ℝ)*(v+1)+1/2+2*(217/1000:ℝ)*(406/1000) by linarith)
    nlinarith only [e]
  · rw [max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
    have e := mul_nonneg (show 0 ≤ v-1 by linarith) (show 0 ≤
      -(283/1000:ℝ)*(v+1)-1/2-2*(217/1000:ℝ)*(406/1000)+(49/20-1) by linarith)
    nlinarith only [e]

theorem dense_pdf_density_window (d v F e : ℝ)
    (dp : 0 ≤ d) (du : d ≤ 1) (dl : 19/20 ≤ d^2)
    (lower : d^2-1/4000 ≤ F)
    (upper : F ≤ d-(1-3*d/4)*(v-1)+e)
    (err : e ≤ 1/100000) :
    v ≤ 1093/1000 := by
  have dd : (9746/10000:ℝ) ≤ d := by
    by_contra h
    have p := mul_nonneg (show 0 ≤ (9746/10000:ℝ)-d by linarith)
      (show 0 ≤ (9746/10000:ℝ)+d by linarith)
    nlinarith only [dl,p]
  have c : 0 < 1-3*d/4 := by linarith
  have sq := sq_nonneg (d-9746/10000)
  have t : d-d^2+1/4000+e ≤ (93/1000:ℝ)*(1-3*d/4) := by
    nlinarith only [sq,dd,err]
  have a : (1-3*d/4)*(v-1) ≤ d-d^2+1/4000+e := by linarith only [lower,upper]
  have h : v-1 ≤ (93/1000:ℝ) := (mul_le_mul_left c).mp
    (a.trans (by simpa only [mul_comm (93/1000:ℝ)] using t))
  linarith only [h]

theorem dense_pdf_hall_deficit (t K ρ : ℝ) (tp : 0 ≤ t) (kp : 0 ≤ K) (r : 1 ≤ ρ) :
    min t (max (K-(ρ-1)*t) 0) ≤ K/ρ := by
  have rp : 0 < ρ := by linarith
  have p : 0 ≤ K/ρ := div_nonneg kp rp.le
  by_cases h : t ≤ K/ρ
  · exact (min_le_left _ _).trans h
  · refine (min_le_right _ _).trans (max_le ?_ p)
    have e := mul_le_mul_of_nonneg_left (le_of_not_ge h) (show 0 ≤ ρ-1 by linarith)
    have eq : (ρ-1)*(K/ρ) = K-K/ρ := by field_simp [rp.ne']; ring
    rw [eq] at e
    linarith only [e]

end
end Erdos708
