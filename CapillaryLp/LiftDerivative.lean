import CapillaryLp.BoundaryAverage
import CapillaryLp.CompactParts

/-! # The correction for nonzero Robin data and its derivative -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open MeasureTheory

variable {s : Set (E n)} {F : E n × E n → X} {G : E n × E n → E n}

variable {η : E n → ℝ} {K : E n × E n → ℝ}

def meanValue (R : ℝ) (η u : E n → ℝ) := averageOp R (η ∘ Prod.snd) u
def normalLift (R : ℝ) (η u : E n → ℝ) (x : E n) := depth R x * meanValue R η u x

theorem Cutoff.rim (h : Cutoff R η) (hR : 0 < R) (hx : ‖x‖ = R) (u : E n → ℝ) :
    meanValue R η u x = u x := by
  simp only [meanValue,averageOp,intField,Function.comp_apply,sample,depth_zero hR hx,zero_smul,
    add_zero,integral_mul_const,h.mass,one_mul]

theorem Cutoff.integrand_cd (h : Cutoff R η) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (fun p : E n × E n => η p.2 * u (sample R p)) :=
  ((h.smooth.of_le (by simp)).comp contDiff_snd).mul (hu.comp ((sample_cd n R).of_le (by simp)))

theorem Cutoff.mean_diff (h : Cutoff R η) (hu : ContDiff ℝ 1 u) (x : E n) :
    DifferentiableAt ℝ (meanValue R η u) x :=
  (intField_D (disk_compact n R) (h.integrand_cd hu) x).differentiableAt

theorem Cutoff.lift_deriv (h : Cutoff R η) (hu : ContDiff ℝ 1 u) (x b : E n) :
    fderiv ℝ (normalLift R η u) x b = depth R x * fderiv ℝ (meanValue R η u) x b +
      fderiv ℝ (depth R) x b * meanValue R η u x := by
  unfold normalLift
  rw [fderiv_fun_mul ((depth_cd n R).differentiable (by simp) x) (h.mean_diff hu x)]
  simp [mul_comm]

theorem Cutoff.lift_robin (h : Cutoff R η) (hR : 0 < R) (hu : ContDiff ℝ 1 u)
    (hx : ‖x‖ = R) :
    fderiv ℝ (normalLift R η u) x x - normalLift R η u x = u x := by
  rw [h.lift_deriv hu,normalLift,h.rim hR hx,depth_radial hR hx,depth_zero hR hx]
  ring

def shiftDir (R : ℝ) (b : E n) (p : E n × E n) := fderiv ℝ (sample R) p (b,0)

theorem shiftDir_cd (R : ℝ) (b : E n) : ContDiff ℝ ∞ (shiftDir R b) :=
  ((sample_cd n R).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem Cutoff.mean_deriv (h : Cutoff R η) (hu : ContDiff ℝ 1 u) (x b : E n) :
    fderiv ℝ (meanValue R η u) x b =
      ∫ y in disk n R, η y * fderiv ℝ u (sample R (x,y)) (shiftDir R b (x,y)) := by
  refine (intField_deriv (disk_compact n R) (h.integrand_cd hu) x b).trans ?_
  apply setIntegral_congr_fun measurableSet_closedBall
  intro y _
  have hc := (h.smooth.differentiable (by simp) y).comp (x,y) differentiableAt_snd
  have hd := (hu.differentiable one_ne_zero (sample R (x,y))).comp (x,y)
    ((sample_cd n R).differentiable (by simp) _)
  change fderiv ℝ ((η ∘ Prod.snd) * (u ∘ sample R)) (x,y) (b,0) = _
  rw [(hc.hasFDerivAt.mul hd.hasFDerivAt).fderiv]
  rw [fderiv_comp _ (h.smooth.differentiable (by simp) y) differentiableAt_snd,
    fderiv_comp _ (hu.differentiable one_ne_zero _) ((sample_cd n R).differentiable (by simp) _)]
  rw [fderiv_snd]
  simp [shiftDir]


end CapillaryLp.DiskSpace

