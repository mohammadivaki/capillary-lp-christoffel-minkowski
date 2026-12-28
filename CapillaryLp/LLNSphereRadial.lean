import CapillaryLp.LLNSphereApprox
import CapillaryLp.Rotation

/-! # The equation for the extension constant on rays -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

def project (R : ℝ) (x : E n) := (R / ‖x‖) • x

def onRays (R : ℝ) (u : E n → ℝ) := u ∘ project R

theorem project_smooth (R : ℝ) (hx : x ≠ 0) : ContDiffAt ℝ ∞ (project R) x := by
  have hn : ContDiffAt ℝ ∞ (fun z : E n => ‖z‖) x := contDiffAt_id.norm ℝ hx
  exact (contDiffAt_const.div hn (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id

theorem project_norm (hR : 0 < R) (hx : x ≠ 0) : ‖project R x‖ = R := by
  have hn := norm_pos_iff.mpr hx
  rw [project,norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hR hn),div_mul_cancel₀ _ hn.ne']

theorem project_eq (hR : 0 < R) (hx : ‖x‖ = R) : project R x = x := by
  simp [project,hx,hR.ne']

theorem onRays_c2 (hR : 0 < R) (hu : C2 R u) (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (onRays R u) x :=
  (hu _ (mem_disk.mpr (project_norm hR hx).le)).comp x ((project_smooth R hx).of_le (by simp))

theorem onRays_scale (R : ℝ) (u : E n → ℝ) (x : E n) {t : ℝ} (ht : 0 < t) :
    onRays R u (t • x) = onRays R u x := by
  simp [onRays,project,norm_smul,Real.norm_eq_abs,abs_of_pos ht,smul_smul,
    div_mul_eq_div_div_swap,ht.ne']

theorem onRays_D (hR : 0 < R) (hu : C2 R u) (hx : x ≠ 0) :
    fderiv ℝ (onRays R u) x x = 0 := by
  have hc : DifferentiableAt ℝ (onRays R u) ((1:ℝ) • x) := by
    rw [one_smul]
    exact cd2_diff (onRays_c2 hR hu hx)
  have he : (fun t : ℝ => onRays R u (t • x)) =ᶠ[𝓝 1] fun _ => onRays R u x :=
    (eventually_gt_nhds zero_lt_one).mono fun _ ht => onRays_scale R u x ht
  have hd := hc.hasFDerivAt.comp_hasDerivAt (1:ℝ) ((hasDerivAt_id' (1:ℝ)).smul_const x)
  simpa using hd.unique ((hasDerivAt_const (1:ℝ) (onRays R u x)).congr_of_eventuallyEq he)

theorem onRays_D2 (hR : 0 < R) (hu : C2 R u) (hx : x ≠ 0) :
    D2 (onRays R u) x x x = 0 := by
  have he : euler (onRays R u) =ᶠ[𝓝 x] fun _ => 0 :=
    (eventually_ne_nhds hx).mono fun _ hz => onRays_D hR hu hz
  have hh := D_euler (onRays_c2 hR hu hx) x
  rw [he.fderiv_eq,onRays_D hR hu hx] at hh
  simpa using hh.symm

theorem onRays_lap_rim (hR : 0 < R) (hu : C2 R u) (hx : ‖x‖ = R) :
    lap (onRays R u) x = T R u x + u x := by
  have hn (z : E n) (hz : ‖z‖ = R) : z ≠ 0 := norm_pos_iff.mp (by rwa [hz])
  have hh := tangentialLap_zero_rim hR (u:=onRays R u-u)
    (fun z hz => (onRays_c2 hR hu (hn _ hz)).sub (hu _ (mem_disk.mpr hz.le)))
    (fun z hz => by simp [onRays,project_eq hR hz]) hx
  rw [tangentialLap_sub_at R (onRays_c2 hR hu (hn _ hx)) (hu _ (mem_disk.mpr hx.le)),
    sub_eq_zero] at hh
  rw [T,sub_add_cancel,← hh,tangentialLap]
  simp [outward,onRays_D hR hu (hn _ hx),onRays_D2 hR hu (hn _ hx)]

theorem onRays_lap (hR : 0 < R) (hu : C2 R u) (hx : x ≠ 0) :
    lap (onRays R u) x = (R/‖x‖)^2 * (onRays R (T R u) x + onRays R u x) := by
  let t := R/‖x‖
  let L : E n →L[ℝ] E n := t • ContinuousLinearMap.id ℝ _
  have hp := project_norm hR hx
  have hl : onRays R u ∘ L = onRays R u :=
    funext fun z => onRays_scale R u z (div_pos hR (norm_pos_iff.mpr hx))
  have hg : ContDiffAt ℝ 2 (onRays R u) (L x) :=
    onRays_c2 hR hu (norm_pos_iff.mp (by change 0 < ‖project R x‖; rwa [hp]))
  have he := DiskSpace.D2_linear L hg
  rw [hl] at he
  change _ = t^2 * (T R u (project R x) + u (project R x))
  rw [← onRays_lap_rim hR hu hp,lap,lap,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he]
  change D2 (onRays R u) (project R x) (t • e i) (t • e i) = _
  simp [pow_two,mul_assoc]

end CapillaryLp.DiskSpace.LLN
