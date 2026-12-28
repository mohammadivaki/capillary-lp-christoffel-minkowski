import CapillaryLp.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The model cap and the affine Hessian -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

theorem line_deriv (x h : E n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => x + s • h) h t := by
  simpa using (((hasDerivAt_id' t).smul_const h).const_add x)

theorem fderiv_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → F} (hf : DifferentiableAt ℝ f x) (h : E n) :
    HasDerivAt (fun t : ℝ => f (x + t • h)) (fderiv ℝ f x h) 0 :=
  by
    have hg : DifferentiableAt ℝ f (x + (0:ℝ) • h) := by simpa
    simpa [Function.comp_def] using hg.hasFDerivAt.comp_hasDerivAt _ (line_deriv x h 0)

theorem D2_line (hu : DifferentiableAt ℝ (fderiv ℝ u) x) (a b : E n) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u (x + t • a) b) (D2 u x a b) 0 := by
  simpa only [map_zero, zero_add, add_zero, D2] using
    (fderiv_line hu a).clm_apply (hasDerivAt_const (0 : ℝ) b)

theorem D_w (x a : E n) : fderiv ℝ w x a = ⟪x,a⟫ / w x := by
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
  have he := (hd.const_add 1).sqrt (by simp; positivity)
  rw [show fderiv ℝ w x = _ from he.fderiv]
  simp [fderivInnerCLM, w, real_inner_comm a x]
  ring

theorem D2_w (x a b : E n) : D2 w x a b =
    (w x ^ 2 * ⟪a,b⟫ - ⟪x,a⟫ * ⟪x,b⟫) / w x ^ 3 := by
  have hd := D2_line (u := w) (x := x)
    ((w_smooth.contDiffAt.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero) a b
  simp_rw [D_w] at hd
  have hl := fderiv_line (x := x) (w_smooth.differentiable (by simp) _) a
  rw [D_w] at hl
  have hg := ((line_deriv x a 0).inner ℝ (hasDerivAt_const (0 : ℝ) b)).div hl
    (by simpa using (w_pos x).ne')
  rw [hd.unique hg]
  simp only [zero_smul,add_zero,inner_zero_right]
  have hw := w_pos x
  field_simp
  ring

theorem D2_w_pos (x : E n) {a : E n} (ha : a ≠ 0) : 0 < D2 w x a a := by
  rw [D2_w,real_inner_self_eq_norm_sq,w_sq]
  have hc := norm_inner_le_norm (𝕜 := ℝ) x a
  rw [Real.norm_eq_abs] at hc
  have hb : ⟪x,a⟫ ^ 2 ≤ ‖x‖^2 * ‖a‖^2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hc _
  refine div_pos ?_ (pow_pos (w_pos _) _)
  nlinarith [norm_pos_iff.mpr ha]

theorem D_model (R : ℝ) (x a : E n) : fderiv ℝ (model R) x a = ⟪x,a⟫ / w x := by
  unfold model
  simpa [D_w] using
    congrArg (fun l : E n →L[ℝ] ℝ => l a)
      ((w_smooth.differentiable (by simp) x).hasFDerivAt.sub_const
        (Real.sqrt (1 + R^2))⁻¹).fderiv

theorem D2_model (R : ℝ) (x : E n) : D2 (model R) x = D2 w x := by
  have h : fderiv ℝ (model R (n := n)) = fderiv ℝ w := by
    funext y
    ext a
    rw [D_model, D_w]
  rw [D2,h]

theorem height_model (R : ℝ) (x : E n) :
    height (model R) x = (w x)⁻¹ - (Real.sqrt (1 + R^2))⁻¹ := by
  rw [height, D_model, model, real_inner_self_eq_norm_sq]
  have hw := w_pos x
  have h : ‖x‖^2 = w x ^ 2 - 1 := by rw [w_sq]; ring
  rw [h]
  field_simp
  ring

theorem model_cap (n : ℕ) (R : ℝ) : Cap R (model (n := n) R) where
  reg := fun _ _ => ((model_smooth _).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt
  pos := fun x _ a ha => by rw [D2_model]; exact D2_w_pos x ha
  robin := by
    intro x hx
    have h := height_model R x
    rw [w_formula, hx, sub_self] at h
    exact (sub_eq_zero.mp h).symm

theorem grad_model (R : ℝ) (x : E n) : gradient (model R) x = (w x)⁻¹ • x := by
  apply ext_inner_right ℝ
  intro y
  rw [inner_gradient_left, D_model, real_inner_smul_left, div_eq_mul_inv, mul_comm]

theorem point_model (R : ℝ) (x : E n) :
    point (model R) x = normal x - (0,(Real.sqrt (1 + R^2))⁻¹) := by
  simp [point, height_model, grad_model, normal, Prod.mk_sub_mk]

theorem model_angle {θ : ℝ} (hc : 0 < Real.cos θ) (x : E n) :
    model (Real.tan θ) x = w x - Real.cos θ := by
  rw [model, Real.inv_sqrt_one_add_tan_sq hc]

theorem point_angle {θ : ℝ} (hc : 0 < Real.cos θ) (x : E n) :
    point (model (Real.tan θ)) x = normal x - (0,Real.cos θ) := by
  rw [point_model, Real.inv_sqrt_one_add_tan_sq hc]

end CapillaryLp

