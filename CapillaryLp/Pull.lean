import CapillaryLp.Projective
import CapillaryLp.Composition

/-! # Covariance of the Hessian under the centered change of chart -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {z : E n}

theorem D2_factor (x z : E n) : D2 (factor x) z = 0 := D2_affine (tilt x) 1 z

theorem D2_recenter_prod (h : factor x z ≠ 0) : D2V (fun p => factor x p • recenter x p) z = 0 := by
  let L : E n →L[ℝ] E n := (tilt x).smulRight x + ContinuousLinearMap.id ℝ _
  have he : (fun p => factor x p • recenter x p) =ᶠ[𝓝 z] fun p => x + L p := by
    filter_upwards [(factor_cd (m := 1) x z).continuousAt.eventually_ne h] with p hp
    rw [recenter,smul_add,smul_inv_smul₀ hp]
    simp [factor,L,add_smul,add_assoc]
  rw [D2V_congr he,D2V_affine]

theorem D2_pull (h : factor x z ≠ 0) (hu : ContDiffAt ℝ 2 u (recenter x z)) (a b : E n) :
    D2 (pull x u) z a b =
    factor x z * D2 u (recenter x z) (fderiv ℝ (recenter x) z a) (fderiv ℝ (recenter x) z b) :=
  D2_transform hu (recenter_cd h) (factor_cd x z) a b (by rw [D2_factor]; rfl)
    (by rw [D2_recenter_prod h]; rfl)

theorem D2_pull_zero (hu : ContDiffAt ℝ 2 u x) : D2 (pull x u) 0 = D2 u x := by
  apply ContinuousLinearMap.ext
  intro a
  apply ContinuousLinearMap.ext
  intro b
  rw [D2_pull (by simp) (by rwa [recenter_zero]),D_recenter_zero,recenter_zero,factor_zero,one_mul]
  rfl

theorem Hess_pull_zero (hu : ContDiffAt ℝ 2 u x) : Hess (pull x u) 0 = Hess u x := by
  ext i j
  rw [Hess_apply,Hess_apply,D2_pull_zero hu]

theorem pull_w_sq (h : factor x z ≠ 0) :
    pull x w z ^ 2 = w x ^ 2 + w x * D2 w x z z := by
  rw [pull,mul_pow,w_sq,recenter,norm_add_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,D2_w,real_inner_self_eq_norm_sq]
  have hw := w_pos x
  have he : factor x z * w x ^ 2 = w x ^ 2 - ⟪x,z⟫ := by
    rw [factor,tilt_eq]
    field_simp
    ring
  have he' : w x ^ 2 = 1 + ‖x‖^2 := w_sq x
  field_simp
  ring_nf
  grind

theorem D_pull_w_zero (x : E n) : fderiv ℝ (pull x w) 0 = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  rw [D_pull_zero (w_diff x),D_w,tilt_eq]
  change _ = (0:ℝ)
  have := w_pos x
  field_simp
  ring

theorem le_pull_w (h : 0 < factor x z) : w x ≤ pull x w z := by
  have hd : 0 ≤ D2 w x z z := by
    rw [← form_Hess (w_cd2 x)]
    exact form_nn (Hess_w_pos x).posSemidef z
  apply le_of_sq_le_sq _ (show 0 ≤ pull x w z from (mul_pos h (w_pos _)).le)
  rw [pull_w_sq h.ne']
  exact le_add_of_nonneg_right (mul_nonneg (w_pos _).le hd)

end CapillaryLp

