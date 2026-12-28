import CapillaryLp.Radius

/-! # Hessian comparison at a local contact -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

theorem local_min_psd (hu : ContDiffAt ℝ 2 u x) (hm : IsLocalMin u x) :
    (Hess u x).PosSemidef := by
  refine psd_form (isHermitian_hessianMatrix hu) fun a => ?_
  rw [form_Hess hu]
  have ht : Tendsto (fun t : ℝ => x + t • a) (𝓝[>] 0) (𝓝 x) := by
    simpa using (line_deriv x a 0).continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
  exact second_nonneg_line hu hm.fderiv_eq_zero (ht.eventually hm)

theorem local_order (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (he : u x = v x) (hm : ∀ᶠ z in 𝓝 x, u z ≤ v z) :
    (Hess v x - Hess u x).PosSemidef := by
  rw [← Hess_sub hv hu]
  apply local_min_psd (hv.sub hu)
  exact hm.mono fun z hz => by simpa [he] using sub_nonneg.mpr hz

theorem local_second (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x)
    (he : u x = v x) (hm : ∀ᶠ z in 𝓝 x, u z ≤ v z) (a : E n) :
    D2 u x a a ≤ D2 v x a a := by
  have hn := form_nn (local_order hu hv he hm) a
  rwa [form_sub,form_Hess hu,form_Hess hv,sub_nonneg] at hn

end CapillaryLp

