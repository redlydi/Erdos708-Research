import Erdos708.JointABTSharedStrata
import Erdos708.JointABTGoodChain
import Mathlib.Data.Int.LeastGreatest

namespace Erdos708
open MeasureTheory Set Real Finset Filter
open scoped ENNReal Topology
noncomputable section

/-- Countable-search cutoff using the strict under-one convention. -/
def jointABTPlanarStrictCut (q : JointABTPlanarConfiguration) : ℤ :=
  let d (j : ℕ) := (Encodable.decode (α := ℤ) j).getD 0
  d (jointABTSearch (fun q' j => jointABTCutEvent (d j) q') q)

theorem joint_abt_planar_strict_cut_measurable : Measurable jointABTPlanarStrictCut := by
  let d (j : ℕ) := (Encodable.decode (α := ℤ) j).getD 0
  have dm : Measurable d := measurable_of_countable d
  exact dm.comp (joint_abt_search_measurable
    (fun q' j => jointABTCutEvent (d j) q')
    (fun j => joint_abt_cut_event_measurable (d j)))

theorem joint_abt_planar_strict_cut_spec (q : JointABTPlanarConfiguration) (e : ℤ)
    (h : jointABTCutEvent e q) :
    jointABTCutEvent (jointABTPlanarStrictCut q) q := by
  let d (j : ℕ) := (Encodable.decode (α := ℤ) j).getD 0
  have he : d (Encodable.encode e) = e := by simp [d]
  have exist : ∃ j, jointABTCutEvent (d j) q := ⟨Encodable.encode e,he.symm ▸ h⟩
  exact joint_abt_search_spec (fun q' j => jointABTCutEvent (d j) q') q exist

theorem joint_abt_planar_strict_cut_ae :
    ∀ᵐ q ∂jointABTPlanarLaw, StrictMono (fun i => jointABTPlanarX i q) ∧
      jointABTPlanarX (jointABTPlanarStrictCut q) q < 1 ∧
      1 ≤ jointABTPlanarX (jointABTPlanarStrictCut q+1) q := by
  filter_upwards [joint_abt_planar_chain_good] with q H
  obtain ⟨_,_,_,_,_,_,_,sm,low,high⟩ := H
  obtain ⟨l,hl⟩ := (low.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num))).exists
  obtain ⟨r,hr⟩ := (high.eventually_ge_atTop (1:ℝ)).exists
  obtain ⟨i,hi,top⟩ := Int.exists_greatest_of_bdd (P := fun i => jointABTPlanarX i q<1)
    ⟨r,fun k hk => (sm.lt_iff_lt.mp (hk.trans_le hr)).le⟩ ⟨l,hl⟩
  have hi' : 1 ≤ jointABTPlanarX (i+1) q := by
    by_contra! h
    have := top _ h
    omega
  exact ⟨sm,joint_abt_planar_strict_cut_spec q i ⟨hi,hi'⟩⟩

theorem joint_abt_planar_strict_cut_unique (q : JointABTPlanarConfiguration)
    (sm : StrictMono (fun i => jointABTPlanarX i q)) (i j : ℤ)
    (hi : jointABTCutEvent i q) (hj : jointABTCutEvent j q) : i=j := by
  apply le_antisymm
  · by_contra! h
    exact (not_lt_of_ge (hj.2.trans (sm.monotone (by omega)))) hi.1
  · by_contra! h
    exact (not_lt_of_ge (hi.2.trans (sm.monotone (by omega)))) hj.1

end
end Erdos708
