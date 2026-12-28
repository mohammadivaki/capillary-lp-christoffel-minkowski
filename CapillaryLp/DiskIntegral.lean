import CapillaryLp.SweepVolume

/-! # Integral bounds on balls -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory

def ballVol (n : ℕ) (R : ℝ) : ℝ := volume.real (disk n R)

theorem ballVol_pos (n : ℕ) (hR : 0 < R) : 0 < ballVol n R :=
  ENNReal.toReal_pos (measure_closedBall_pos volume 0 hR).ne'
    (disk_compact n R).measure_lt_top.ne

theorem ballVol_center (x : E n) (r : ℝ) : volume.real (closedBall x r) = ballVol n r := by
  rw [Measure.real_def,Measure.addHaar_closedBall_center]
  rfl

theorem integral_upper (hu : ContinuousOn u (disk n R)) {M : ℝ}
    (hm : ∀ x ∈ disk n R, u x ≤ M) :
    (∫ x in disk n R, u x) ≤ ballVol n R * M := by
  have hc : ContinuousOn (fun _ : E n => M) (disk n R) := continuousOn_const
  have h := setIntegral_mono_on (μ := volume) (hu.integrableOn_compact (disk_compact n R))
    (hc.integrableOn_compact (disk_compact n R)) (disk_compact n R).measurableSet hm
  rwa [setIntegral_const,smul_eq_mul] at h

theorem integral_mono_disk (hu : ContinuousOn u (disk n R))
    (hp : ∀ x ∈ disk n R, 0 ≤ u x) {S : Set (E n)} (hs : S ⊆ disk n R) :
    (∫ x in S, u x) ≤ ∫ x in disk n R, u x :=
  setIntegral_mono_set (hu.integrableOn_compact (disk_compact n R))
    ((ae_restrict_iff' (disk_compact n R).measurableSet).mpr (Eventually.of_forall hp))
    (Eventually.of_forall fun _ h => hs h)

theorem integral_lower (hu : ContinuousOn u (disk n R))
    (hp : ∀ x ∈ disk n R, 0 ≤ u x) {r c : ℝ}
    (hs : closedBall x r ⊆ disk n R) (hm : ∀ y ∈ closedBall x r, c ≤ u y) :
    ballVol n r * c ≤ ∫ y in disk n R, u y := by
  refine le_trans ?_ (integral_mono_disk hu hp hs)
  have hc : ContinuousOn (fun _ : E n => c) (closedBall x r) := continuousOn_const
  have h := setIntegral_mono_on (μ := volume) (hc.integrableOn_compact (isCompact_closedBall _ _))
    ((hu.mono hs).integrableOn_compact (isCompact_closedBall _ _)) measurableSet_closedBall hm
  rwa [setIntegral_const,smul_eq_mul,ballVol_center] at h

theorem half_subset (n : ℕ) (hR : 0 < R) : disk n (R/2) ⊆ disk n R :=
  closedBall_subset_closedBall (by linarith)

theorem cont_bounded (hu : ContinuousOn u (disk n R)) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x ∈ disk n R, u x ≤ B := by
  obtain ⟨B,h⟩ := (disk_compact n R).bddAbove_image hu
  exact ⟨max 1 B,le_max_left _ _,fun _ hx => (h (mem_image_of_mem u hx)).trans (le_max_right _ _)⟩

theorem cont_lower (hR : 0 < R) (hu : ContinuousOn u (disk n R))
    (hp : ∀ x ∈ disk n R, 0 < u x) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x ∈ disk n R, c ≤ u x := by
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMinOn ⟨_,zero_mem_disk n hR.le⟩ hu
  exact ⟨min (u x) 1,lt_min (hp x hx) zero_lt_one,min_le_right _ _,
    fun _ hy => (min_le_left _ _).trans (hm hy)⟩


end CapillaryLp

