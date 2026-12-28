import CapillaryLp.Disk
import CapillaryLp.Radius

/-! # The affine functions satisfying the homogeneous boundary condition -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}


theorem disk_constant {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E n → F} (hR : 0 < R) (hd : ∀ x ∈ disk n R, DifferentiableAt ℝ f x)
    (hz : ∀ x ∈ disk n R, fderiv ℝ f x = 0) (hx : x ∈ disk n R) (hy : y ∈ disk n R) :
    f x = f y := by
  refine (disk_convex n R).is_const_of_fderivWithin_eq_zero
    (fun z hz => (hd z hz).differentiableWithinAt) ?_ hx hy
  intro z hm
  rw [(hd z hm).fderivWithin (disk_unique n hR _ hm),hz z hm]

theorem even_flat (hn : 0 < n) (hR : 0 < R) (hu : C2 R u) (hr : Robin R u)
    (he : EvenOn R u) (hz : ∀ x ∈ disk n R, Hess u x = 0) : EqOn u 0 (disk n R) := by
  have h0 := zero_mem_disk n hR.le
  have hg := even_grad hR hu he h0
  rw [neg_zero] at hg
  have hg0 : gradient u 0 = 0 := by
    apply ext_inner_right ℝ
    intro a
    have hh := congrArg (fun z => ⟪z,a⟫) hg
    simp only [inner_neg_left] at hh
    rw [inner_zero_left]
    linarith
  have hd : ∀ x ∈ disk n R, fderiv ℝ (fderiv ℝ u) x = 0 := by
    intro x hx
    ext a b
    change D2 u x a b = 0
    rw [← Hess_pair (hu _ hx),hz x hx]
    simp
  have hf (x) (hx : x ∈ disk n R) : fderiv ℝ u x = 0 := by
    rw [disk_constant hR (fun _ hz => hu.diffD hz) hd hx h0]
    ext a
    rw [← inner_gradient_left,hg0,inner_zero_left]
    rfl
  let c := R • e (⟨0,hn⟩ : Fin n)
  have hc : ‖c‖ = R := by unfold c; rw [norm_smul,norm_e,mul_one,Real.norm_of_nonneg hR.le]
  have hm := mem_disk.mpr hc.le
  intro x hx
  rw [disk_constant hR (fun _ hz => hu.diff hz) hf hx hm,← hr c hc,hf c hm]
  rfl


end CapillaryLp

