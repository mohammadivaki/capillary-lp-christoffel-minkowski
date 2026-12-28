import CapillaryLp.Calculus

/-! # The second derivative of a scalar multiple -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E n → F}

theorem cd2_diff (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ f x :=
  hf.differentiableAt (by norm_num)

theorem cd2_diffD (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (fderiv ℝ f) x :=
  (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

abbrev D2V (f : E n → F) (x : E n) := fderiv ℝ (fderiv ℝ f) x

theorem D2V_line (hf : ContDiffAt ℝ 2 f x) (a b : E n) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (x + t • a) b) (D2V f x a b) 0 := by
  simpa only [zero_smul,add_zero,map_zero,D2V] using
    (fderiv_line (cd2_diffD hf) a).clm_apply (hasDerivAt_const (0:ℝ) b)

theorem D2V_smul (hu : ContDiffAt ℝ 2 u x) (hf : ContDiffAt ℝ 2 f x) (a b : E n) :
    D2V (fun y => u y • f y) x a b =
      u x • D2V f x a b + fderiv ℝ u x a • fderiv ℝ f x b +
      (fderiv ℝ u x b • fderiv ℝ f x a + D2 u x a b • f x) := by
  have hd := D2V_line (hu.smul hf) a b
  have he := ((fderiv_line (cd2_diff hu) a).smul (D2V_line hf a b)).add
    ((D2V_line hu a b).smul (fderiv_line (cd2_diff hf) a))
  simp only [zero_smul,add_zero] at he
  refine hd.unique (he.congr_of_eventuallyEq ?_)
  have ht : Tendsto (fun t : ℝ => x + t • a) (𝓝 0) (𝓝 x) := by
    simpa using (line_deriv x a 0).continuousAt.tendsto
  filter_upwards [ht.eventually (hu.eventually (by simp)),
    ht.eventually (hf.eventually (by simp))] with t hu' hf'
  rw [fderiv_smul (cd2_diff hu') (cd2_diff hf')]
  rfl

theorem D2_mul (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) (a b : E n) :
    D2 (fun y => u y * v y) x a b = u x * D2 v x a b + fderiv ℝ u x a * fderiv ℝ v x b +
      (fderiv ℝ u x b * fderiv ℝ v x a + D2 u x a b * v x) :=
  D2V_smul hu hv a b

theorem w_cd2 (x : E n) : ContDiffAt ℝ 2 w x :=
  (w_smooth.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt

theorem w_diff (x : E n) : DifferentiableAt ℝ w x := cd2_diff (w_cd2 x)


end CapillaryLp

