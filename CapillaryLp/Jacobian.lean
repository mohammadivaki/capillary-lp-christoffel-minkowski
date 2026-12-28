import CapillaryLp.Sweep
import CapillaryLp.Hessian
import Mathlib.LinearAlgebra.Transvection.Basic

/-! # The Jacobian of the capillary parallel map -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open LinearMap

/-- Two elementary row operations reduce the differential to a block diagonal map. -/
theorem det_plane (L : Space n →ₗ[ℝ] Space n) (H : E n →ₗ[ℝ] E n)
    (x a : E n) (c : ℝ)
    (hf : ∀ h : Space n, (L h).1 = H h.1 + h.2 • a)
    (hg : ∀ h : Space n, plane (L h) x = h.2 * c) :
    L.det = c * H.det := by
  let f : Space n →ₗ[ℝ] ℝ := (innerSL ℝ x).toLinearMap.comp (LinearMap.fst _ _ _)
  let g : Space n →ₗ[ℝ] ℝ := LinearMap.snd _ _ _
  let A := LinearMap.transvection f (0, (1:ℝ))
  let B := LinearMap.transvection g (a, c-1)
  have he : A.comp L = B.comp (H.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
    refine LinearMap.ext fun h => Prod.ext ?_ ?_
    · simp [A,B,transvection.apply,g,hf]
    · have h' := hg h
      unfold plane at h'
      simp only [A,B,transvection.apply,comp_apply,Prod.snd_add,Prod.smul_snd,
        smul_eq_mul,f,g,ContinuousLinearMap.coe_coe,innerSL_apply_apply,
        fst_apply,snd_apply,prodMap_apply,id_apply,mul_one]
      rw [real_inner_comm]
      linarith
  have hd := congrArg (fun T : Space n →ₗ[ℝ] Space n => T.det) he
  rw [det_comp,det_comp,det_prodMap,det_id] at hd
  simpa [A,B,transvection.det,f,g,add_sub_cancel] using hd

variable {p : Space n}

theorem sweep_hasDeriv (hu : ContDiffAt ℝ 2 u p.1) (hv : ContDiffAt ℝ 2 v p.1) :
    HasFDerivAt (sweep u v) (fderiv ℝ (sweep u v) p) p := by
  have h1 := (point_reg hu).differentiableAt one_ne_zero
  have h2 := (point_reg hv).differentiableAt one_ne_zero
  exact ((h1.comp p differentiableAt_fst).add
    (differentiableAt_snd.smul (h2.comp p differentiableAt_fst))).hasFDerivAt

set_option maxHeartbeats 600000 in
theorem D_sweep (hu : ContDiffAt ℝ 2 u p.1) (hv : ContDiffAt ℝ 2 v p.1)
    (h : Space n) : fderiv ℝ (sweep u v) p h =
      fderiv ℝ (point u) p.1 h.1 +
        (p.2 • fderiv ℝ (point v) p.1 h.1 + h.2 • point v p.1) := by
  have h1 := ((point_reg hu).differentiableAt one_ne_zero).hasFDerivAt.comp p hasFDerivAt_fst
  have h2 := ((point_reg hv).differentiableAt one_ne_zero).hasFDerivAt.comp p hasFDerivAt_fst
  rw [show fderiv ℝ (sweep u v) p = _ from (h1.add (hasFDerivAt_snd.smul h2)).fderiv]
  simp

theorem sweep_det (hu : ContDiffAt ℝ 2 u p.1) (hv : ContDiffAt ℝ 2 v p.1) :
    (fderiv ℝ (sweep u v) p).det =
      v p.1 * (Hess u p.1 + p.2 • Hess v p.1).det := by
  let A := (fderiv ℝ (gradient u) p.1).toLinearMap
  let B := (fderiv ℝ (gradient v) p.1).toLinearMap
  have hd : (A+p.2 • B).det = (Hess u p.1 + p.2 • Hess v p.1).det := by
    rw [← det_toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, map_add,
      map_smul,Hess_toMatrix hu,Hess_toMatrix hv]
  rw [← hd]
  refine det_plane (fderiv ℝ (sweep u v) p).toLinearMap _ p.1 (gradient v p.1) _ ?_ ?_
  · intro h
    change (fderiv ℝ (sweep u v) p h).1 = _
    rw [D_sweep hu hv,D_point hu,D_point hv]
    simp [A,B,point,add_assoc]
  · intro h
    change plane (fderiv ℝ (sweep u v) p h) _ = _
    rw [D_sweep hu hv,plane_add,plane_add,plane_smul,plane_smul,
      D_point_normal hu,D_point_normal hv,plane_point_self]
    ring

end CapillaryLp

