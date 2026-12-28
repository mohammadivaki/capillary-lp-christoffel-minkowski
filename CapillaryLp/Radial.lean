import CapillaryLp.Higher
import CapillaryLp.MdDeriv
import CapillaryLp.SupportBounds

/-! # Radial derivatives of the matrices of the two Hessians -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

theorem w_cd3 (x : E n) : ContDiffAt ℝ 3 w x := w_smooth.contDiffAt.of_le (by simp)

theorem w_cd4 (x : E n) : ContDiffAt ℝ 4 w x := w_smooth.contDiffAt.of_le (by simp)

def evalForm (a b : E n) : Mat n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => form A a b
    map_add' := fun A B => form_add A B a b
    map_smul' := fun t A => form_smul t A a b }

theorem form_D_Hess (hu : ContDiffAt ℝ 3 u x) (a b c : E n) :
    form (fderiv ℝ (Hess u) x a) b c = D3 u x a b c := by
  have he : (fun y => evalForm b c (Hess u y)) =ᶠ[𝓝 x] fun y => D2 u y b c :=
    (hu.eventually (by simp)).mono fun _ hy => form_Hess (cd3_to2 hy) b c
  rw [← D_pair hu,← he.fderiv_eq]
  exact (D_linear (evalForm b c) (f := Hess u) ((cd3_Hess hu).differentiableAt one_ne_zero) a).symm

theorem D_Hess_symm (hu : ContDiffAt ℝ 3 u x) (a : E n) :
    (fderiv ℝ (Hess u) x a).IsHermitian := by
  rw [D_Hess hu,isHermitian_iff_isSymm,IsSymm]
  ext i j
  exact D3_right hu a (e j) (e i)

theorem w_radial_identity (x a : E n) :
    w x ^ 3 * D3 w x x a a + 3 * (‖x‖^2 / w x^2) * w x^3 * D2 w x a a =
      2 * (‖x‖^2 * ‖a‖^2 - ⟪x,a⟫^2) := by
  have h (z : E n) :
      w z ^ 3 * D2 w z a a = w z ^ 2 * ‖a‖^2 - ⟪z,a⟫^2 := by
    rw [D2_w,mul_div_cancel₀ _ (pow_pos (w_pos z) _).ne',real_inner_self_eq_norm_sq,pow_two ⟪z,a⟫]
  have hw := fderiv_line (w_diff x) x
  have hd := fderiv_line (f := fun z => D2 w z a a)
    ((pairOf a a).differentiableAt.comp x ((cd3_D2 (w_cd3 x)).differentiableAt one_ne_zero)) x
  rw [D_pair (w_cd3 x)] at hd
  rw [D_w,real_inner_self_eq_norm_sq] at hw
  have h1 := (hw.pow 3).mul hd
  have h2 := ((hw.pow 2).mul_const (‖a‖^2)).sub
    (((line_deriv x x 0).inner ℝ (hasDerivAt_const (0:ℝ) a)).pow 2)
  have he := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => h _))
  norm_num [Pi.pow_apply] at he
  have h0 := w_pos x
  field_simp at he ⊢
  linarith only [he]

theorem w_radial_lower (x : E n) :
    (fderiv ℝ (Hess w) x x + (3:ℝ) • Hess w x).PosSemidef := by
  apply psd_form ((D_Hess_symm (w_cd3 x) x).add
    ((Hess_w_pos x).smul (by norm_num : (0:ℝ) < 3)).isHermitian)
  intro a
  rw [form_add,form_smul,form_D_Hess (w_cd3 x),form_Hess (w_cd2 x)]
  have he := w_radial_identity x a
  have h := pow_le_pow_left₀ (abs_nonneg _) (xy_estimate x a) 2
  rw [sq_abs,mul_pow] at h
  have hw := w_pos x
  have hl : ‖x‖^2 / w x^2 ≤ 1 := (div_le_one (by positivity)).mpr (by rw [w_sq]; linarith)
  have hd : 0 ≤ D2 w x a a := by
    rw [← form_Hess (w_cd2 x)]
    exact form_nn (Hess_w_pos _).posSemidef _
  apply nonneg_of_mul_nonneg_right _ (pow_pos hw 3)
  linarith only [he,h,mul_le_mul_of_nonneg_right hl (mul_nonneg (pow_pos hw 3).le hd)]

theorem w_radial (x : E n) : D2 w x x x = ‖x‖^2 / w x^3 := by
  rw [D2_w,real_inner_self_eq_norm_sq,w_sq]
  ring

theorem w_tangent (x a : E n) (ha : ⟪x,a⟫ = 0) : D2 w x a a = ‖a‖^2 / w x := by
  rw [D2_w,real_inner_self_eq_norm_sq,ha]
  have := w_pos x
  field_simp
  ring

theorem w_cross (x a : E n) (ha : ⟪x,a⟫ = 0) : D2 w x a x = 0 := by
  rw [D2_w,ha,real_inner_comm x a,ha]
  ring


end CapillaryLp

