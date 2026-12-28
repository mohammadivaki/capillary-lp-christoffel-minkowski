import CapillaryLp.Support
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Extrema in the closed ball with radial boundary conditions -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

theorem along_nonneg {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a 0)
    (hm : ∀ t ∈ Icc (0:ℝ) 1, f 0 ≤ f t) : 0 ≤ a := by
  apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds zero_lt_one)] with t ht ht'
  change 0 < t at ht
  rw [slope_def_field,sub_zero]
  exact div_nonneg (sub_nonneg.mpr (hm t ⟨ht.le,le_of_lt ht'⟩)) ht.le

theorem min_deriv_nonneg (hd : DifferentiableAt ℝ u x) (hx : x ∈ disk n R)
    (hm : ∀ y ∈ disk n R, u x ≤ u y) (hy : y ∈ disk n R) :
    0 ≤ fderiv ℝ u x (y-x) := by
  apply along_nonneg (fderiv_line hd _)
  intro t ht
  simpa only [zero_smul,add_zero] using hm _ (along_mem hx hy ht)

theorem min_radial_nonpos (hd : DifferentiableAt ℝ u x) (hx : x ∈ disk n R)
    (hm : ∀ y ∈ disk n R, u x ≤ u y) : fderiv ℝ u x x ≤ 0 := by
  simpa using min_deriv_nonneg hd hx hm
    (zero_mem_disk n ((norm_nonneg _).trans (mem_disk.mp hx)))

theorem linear_nonneg_disk {f : E n →L[ℝ] ℝ} (hR : 0 < R)
    (hn : ∀ y ∈ disk n R, 0 ≤ f y) : f = 0 := by
  ext y
  by_cases hy : y = 0
  · simp [hy]
  have hp := norm_pos_iff.mpr hy
  let c := R / ‖y‖
  have hc : 0 < c := div_pos hR hp
  have hm : c • y ∈ disk n R := by
    rw [mem_disk,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact (div_mul_cancel₀ _ hp.ne').le
  have ha := hn _ hm
  have hb := hn (-(c • y)) (by simpa using hm)
  rw [map_smul,smul_eq_mul] at ha
  rw [map_neg,map_smul,smul_eq_mul] at hb
  exact (mul_eq_zero.mp (show c * f y = 0 by linarith)).resolve_left hc.ne'

theorem min_stationary (hR : 0 < R) (hd : DifferentiableAt ℝ u x) (hx : x ∈ disk n R)
    (hm : ∀ y ∈ disk n R, u x ≤ u y)
    (hb : ‖x‖ = R → 0 ≤ fderiv ℝ u x x) : fderiv ℝ u x = 0 := by
  rcases (mem_disk.mp hx).lt_or_eq with hi|he
  · have hl : IsLocalMin u x :=
      Filter.eventually_of_mem (closedBall_mem_nhds_of_mem
        (show x ∈ ball (0 : E n) R by simpa [mem_ball])) (fun y hy => hm y hy)
    exact hl.fderiv_eq_zero
  · apply linear_nonneg_disk hR
    intro y hy
    have h := min_deriv_nonneg hd hx hm hy
    rw [map_sub] at h
    exact (hb he).trans (sub_nonneg.mp h)

theorem min_stationary_robin (hR : 0 < R) (hd : DifferentiableAt ℝ u x)
    (hx : x ∈ disk n R) (hr : Robin R u) (hm : ∀ y ∈ disk n R, u x ≤ u y)
    (hp : 0 ≤ u x) : fderiv ℝ u x = 0 :=
  min_stationary hR hd hx hm fun he => (hr x he).symm ▸ hp

theorem min_interior_robin (hd : DifferentiableAt ℝ u x) (hx : x ∈ disk n R)
    (hr : Robin R u) (hm : ∀ y ∈ disk n R, u x ≤ u y) (hp : 0 < u x) : ‖x‖ < R := by
  exact (mem_disk.mp hx).lt_of_ne fun he =>
    ((hr x he) ▸ min_radial_nonpos hd hx hm : u x ≤ 0).not_gt hp

end CapillaryLp

