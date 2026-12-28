import CapillaryLp.SweepVolume
import CapillaryLp.DiskIntegral
import CapillaryLp.Product

/-! # The volume of a gradient image and its stability under perturbations -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory

structure Strict (R : ℝ) (u : E n → ℝ) : Prop where
  reg : C2 R u
  pos : ∀ z ∈ disk n R, ∀ h : E n, h ≠ 0 → 0 < D2 u z h h

theorem Cap.strictOn (hu : Cap R u) : Strict R u := ⟨hu.reg,hu.pos⟩

theorem Strict.mono (hu : Strict R u) {r : ℝ} (hr : r ≤ R) : Strict r u :=
  ⟨fun _ hx => hu.reg _ (closedBall_subset_closedBall hr hx),
    fun _ hx => hu.pos _ (closedBall_subset_closedBall hr hx)⟩

theorem Strict.pd (hu : Strict R u) (hx : x ∈ disk n R) : (Hess u x).PosDef :=
  Hess_pos (hu.reg _ hx) (hu.pos _ hx)

theorem Strict.tangent (hu : Strict R u) (hx : x ∈ disk n R) (hy : y ∈ disk n R) :
    u x + ⟪gradient u x, y-x⟫ ≤ u y := by
  rcases eq_or_ne x y with rfl|h
  · simp
  rw [inner_gradient_left]
  exact (strict_tangent hu.reg hu.pos hx hy h).le

theorem Strict.grad_inj (hu : Strict R u) : InjOn (gradient u) (disk n R) := by
  intro x hx y hy he
  by_contra h
  have hi := strict_tangent hu.reg hu.pos hx hy h
  have hj := strict_tangent hu.reg hu.pos hy hx (Ne.symm h)
  simp only [← inner_gradient_left,inner_sub_right,he] at hi hj
  linarith

theorem grad_det (hu : ContDiffAt ℝ 2 u x) :
    (fderiv ℝ (gradient u) x).det = (Hess u x).det := by
  rw [← Hess_toMatrix hu,LinearMap.det_toMatrix]

theorem Strict.image_volume (hu : Strict R u) :
    volume.real (gradient u '' disk n R) = ∫ x in disk n R, (Hess u x).det := by
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (f := gradient u) (f' := fderiv ℝ (gradient u)) (disk_compact n R).measurableSet
    (fun x hx => (grad_diff (hu.reg x hx)).hasFDerivAt.hasFDerivWithinAt)
    hu.grad_inj (fun _ => (1:ℝ))
  rw [setIntegral_const,smul_eq_mul,mul_one] at h
  refine h.trans (setIntegral_congr_fun (disk_compact n R).measurableSet ?_)
  intro x hx
  change |(fderiv ℝ (gradient u) x).det| • (1:ℝ) = _
  rw [grad_det (hu.reg _ hx),abs_of_pos (hu.pd hx).det_pos,smul_eq_mul,mul_one]

theorem Strict.volume_mono (hu : Strict R u) {r : ℝ} (hv : Strict r v)
    (hi : gradient u '' disk n R ⊆ gradient v '' disk n r) :
    (∫ x in disk n R, (Hess u x).det) ≤ ∫ x in disk n r, (Hess v x).det := by
  rw [← hu.image_volume,← hv.image_volume]
  exact measureReal_mono hi ((disk_compact n r).image_of_continuousOn hv.reg.grad_cont).measure_lt_top.ne

theorem Strict.volume_bound (hu : Strict R u) {M : ℝ}
    (hm : ∀ x ∈ disk n R, ‖gradient u x‖ ≤ M) :
    (∫ x in disk n R, (Hess u x).det) ≤ ballVol n M := by
  rw [← hu.image_volume]
  apply measureReal_mono _ (disk_compact n M).measure_lt_top.ne
  rintro _ ⟨x,hx,rfl⟩
  exact mem_disk.mpr (hm x hx)

theorem exists_grad_of_boundary (hR : 0 < R) (hu : C2 R u) (hx : x ∈ disk n R)
    {p : E n} (hb : ∀ y : E n, ‖y‖ = R → u x - ⟪p,x⟫ < u y - ⟪p,y⟫) :
    p ∈ gradient u '' disk n R := by
  let f (z : E n) := u z - ⟪p,z⟫
  have hc : ContinuousOn f (disk n R) := hu.cont.sub (continuousOn_const.inner continuousOn_id)
  obtain ⟨z,hz,hm⟩ := (disk_compact n R).exists_isMinOn ⟨x,hx⟩ hc
  have hd : DifferentiableAt ℝ f z :=
    (hu.diff hz).sub (differentiableAt_const p |>.inner ℝ differentiableAt_id)
  have he := min_stationary hR hd hz (fun _ hy => hm hy)
    (fun h => False.elim ((hb _ h).not_ge (hm hx)))
  refine ⟨z,hz,ext_inner_right ℝ fun a => ?_⟩
  have ha := congrArg (fun l : E n →L[ℝ] ℝ => l a) he
  have hi : DifferentiableAt ℝ (fun y : E n => y) z := differentiableAt_id
  unfold f at ha
  rw [fderiv_fun_sub (hu.diff hz) ((differentiableAt_const p).inner ℝ hi)] at ha
  change fderiv ℝ u z a - fderiv ℝ (fun y => ⟪p,y⟫) z a = 0 at ha
  rw [fderiv_inner_apply ℝ (differentiableAt_const p) hi] at ha
  rw [inner_gradient_left]
  simpa [sub_eq_zero] using ha

theorem image_of_close (hR : 0 < R) (hu : ∀ x ∈ disk n R, ∀ y ∈ disk n R,
      u x + ⟪gradient u x,y-x⟫ + ‖y-x‖^2 / 2 ≤ u y)
    (hv : C2 R v) (hle : ∀ x ∈ disk n R, u x ≤ v x)
    (hlt : ∀ x ∈ disk n R, v x < u x + R^2/8) :
    gradient u '' disk n (R/2) ⊆ gradient v '' disk n R := by
  rintro _ ⟨x,hx,rfl⟩
  have hx' := half_subset n hR hx
  refine exists_grad_of_boundary hR hv hx' fun y hy => ?_
  have hy' := mem_disk.mpr hy.le
  have hd : R/2 ≤ ‖y-x‖ := by linarith [norm_sub_norm_le y x,mem_disk.mp hx]
  have h := hu _ hx' _ hy'
  rw [inner_sub_right] at h
  linarith only [h,hlt _ hx',hle _ hy',pow_le_pow_left₀ (by positivity) hd 2]


end CapillaryLp

