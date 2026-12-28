import CapillaryLp.PolarVolume
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-! # The angular range in the positive quadrant -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module Real
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {r s β : ℝ} {e j : ℕ} {f : ℝ × ℝ → ℝ≥0∞}


def quadrant := Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
def angles := Ioo 0 (π/2)

theorem angles_sin (h : β ∈ angles) : 0 < sin β :=
  sin_pos_of_pos_of_lt_pi h.1 (h.2.trans (by linarith [pi_pos]))

theorem angles_cos (h : β ∈ angles) : 0 < cos β :=
  cos_pos_of_mem_Ioo ⟨lt_trans (by linarith [pi_pos]) h.1,h.2⟩

theorem quadrant_iff {p : ℝ × ℝ} (hp : p ∈ polarCoord.target) :
    polarCoord.symm p ∈ quadrant ↔ p.2 ∈ angles := by
  have hr : 0 < p.1 := hp.1
  have ha : -π < p.2 := hp.2.1
  have hb : p.2 < π := hp.2.2
  change 0 < p.1 * cos p.2 ∧ 0 < p.1 * sin p.2 ↔ _
  rw [mul_pos_iff_of_pos_left hr,mul_pos_iff_of_pos_left hr]
  constructor
  · rintro ⟨hc,hs⟩
    exact ⟨lt_of_not_ge (fun he => (sin_nonpos_of_nonpos_of_neg_pi_le he ha.le).not_gt hs),
      lt_of_not_ge (fun he => (cos_nonpos_of_pi_div_two_le_of_le he
        (by linarith [pi_pos])).not_gt hc)⟩
  exact fun h => ⟨angles_cos h,angles_sin h⟩

theorem quadrant_polar (f : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ p in quadrant, f p =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ angles, ENNReal.ofReal p.1 * f (polarCoord.symm p) := by
  have hm : MeasurableSet quadrant := measurableSet_Ioi.prod measurableSet_Ioi
  set S := Ioi (0 : ℝ) ×ˢ angles
  have hs : MeasurableSet S := measurableSet_Ioi.prod measurableSet_Ioo
  have ht : S ⊆ polarCoord.target := fun p hp =>
    ⟨hp.1,lt_trans (by linarith [pi_pos]) hp.2.1,hp.2.2.trans (by linarith [pi_pos])⟩
  rw [← lintegral_indicator hm,← lintegral_comp_polarCoord_symm]
  conv_rhs => rw [← inter_eq_left.mpr ht,← Measure.restrict_restrict hs,← lintegral_indicator hs]
  apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
  intro p hp
  have he : polarCoord.symm p ∈ quadrant ↔ p ∈ S :=
    (quadrant_iff hp).trans (and_iff_right (show 0 < p.1 from hp.1)).symm
  simp only
  by_cases hh : p ∈ S
  · rw [indicator_of_mem (he.mpr hh),indicator_of_mem hh,smul_eq_mul]
  rw [indicator_of_notMem (mt he.mp hh),indicator_of_notMem hh,smul_zero]

end CapillaryLp.Steiner
