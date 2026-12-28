import CapillaryLp.SigmaOperator

/-! # The derivative in the direction of a variation of the support function -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open Matrix HolderModel
open scoped Matrix.Norms.Elementwise

variable {A : E n → DualMat n} {B : E n → ℝ} {k : ℕ}


theorem sigma_variation (hk : k ≤ n) (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    HasDerivAt (fun t : ℝ => sigma k (u + t • v) x) (linearOp (sigmaOperator k u) v x) 0 := by
  have he := md_hasDeriv hk (affine_deriv (Hess u x) (Hess v x))
    (hasDerivAt_const (0:ℝ) (Hess w x))
  simp only [zero_smul,add_zero,map_zero,mul_zero] at he
  have hh := (he.const_mul (n.choose k:ℝ)).div_const (Hess w x).det
  have hd : linearOp (sigmaOperator k u) v x = (n.choose k:ℝ) *
      ((k:ℝ) * slot k (Hess u x) (Hess w x) (Hess v x)) / (Hess w x).det := by
    rw [linearOp,sigmaOperator_apply hk,sigmaFactor,det_Hess_w,div_inv_eq_mul]
    ring
  rw [hd]
  apply hh.congr_of_eventuallyEq
  filter_upwards with t
  change (n.choose k:ℝ) * md k (Hess (u+t • v) x) (Hess w x) / _ = _
  rw [Hess_add hu (show ContDiffAt ℝ 2 (t • v) x from hv.const_smul t),Hess_smul hv]

theorem spherical_variation (hk : k ≤ n) (hu : ContDiffAt ℝ 2 u x)
    (hv : ContDiffAt ℝ 2 v x) :
    HasDerivAt (fun t : ℝ => sigma k (CapillaryLp.lift (u+t • v)) x)
      (linearOp (sigmaOperator k (CapillaryLp.lift u)) (CapillaryLp.lift v) x) 0 := by
  have hf : ContDiffAt ℝ 2 (CapillaryLp.lift u) x := (w_cd2 x).mul hu
  have hg : ContDiffAt ℝ 2 (CapillaryLp.lift v) x := (w_cd2 x).mul hv
  apply (sigma_variation hk hf hg).congr_of_eventuallyEq
  filter_upwards with t
  have he : CapillaryLp.lift (u+t • v) = CapillaryLp.lift u + t • CapillaryLp.lift v := by
    ext z
    simp [CapillaryLp.lift]
    ring
  rw [he]

theorem conormal_variation (hR : 0 < R) (hu : DifferentiableAt ℝ u x)
    (hv : DifferentiableAt ℝ v x) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (u+t • v) x (mu R x) - R⁻¹ * (u+t • v) x)
      (boundaryOp (conormalFactor R) (CapillaryLp.lift v) x) 0 := by
  rw [boundary_spherical hR hv]
  apply (affine_deriv (fderiv ℝ u x (mu R x) - R⁻¹ * u x)
    (fderiv ℝ v x (mu R x) - R⁻¹ * v x)).congr_of_eventuallyEq
  filter_upwards with t
  rw [fderiv_add hu (hv.const_smul t),fderiv_const_smul hv]
  simp
  ring


end CapillaryLp.DiskSpace

