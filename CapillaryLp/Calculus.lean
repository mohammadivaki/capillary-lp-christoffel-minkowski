import CapillaryLp.Support

/-! # The differential of the inverse Gauss map -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

theorem grad_reg (hu : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 1 (gradient u) x := by
  let L : (E n →L[ℝ] ℝ) ≃ₗᵢ[ℝ] E n := (InnerProductSpace.toDual ℝ _).symm
  exact L.contDiff.contDiffAt.comp x (hu.fderiv_right (m := 1) (by norm_num))

theorem grad_diff (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (gradient u) x :=
  (grad_reg hu).differentiableAt one_ne_zero

theorem grad_pair (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    ⟪fderiv ℝ (gradient u) x a,b⟫ = D2 u x a b := by
  have he : (fun y => ⟪gradient u y,b⟫) = (fun y => fderiv ℝ u y b) :=
    funext fun _ => inner_gradient_left
  have h := congrArg (fun f : E n → ℝ => fderiv ℝ f x a) he
  rw [fderiv_inner_apply ℝ (grad_diff hu) (differentiableAt_const b),
    fderiv_clm_apply ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
      (differentiableAt_const b)] at h
  simpa [D2] using h

theorem point_reg (hu : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 1 (point u) x :=
  (grad_reg hu).prodMk ((hu.of_le (by norm_num : (1:WithTop ℕ∞) ≤ 2)).sub
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_id))

theorem C2.point_cont (hu : C2 R u) : ContinuousOn (point u) (disk n R) :=
  fun _ hx => (point_reg (hu _ hx)).continuousAt.continuousWithinAt

theorem C2.grad_cont (hu : C2 R u) : ContinuousOn (gradient u) (disk n R) :=
  fun _ hx => (grad_reg (hu _ hx)).continuousAt.continuousWithinAt

theorem height_diff (hu : ContDiffAt ℝ 2 u x) : DifferentiableAt ℝ (height u) x :=
  (hu.differentiableAt (by simp)).sub
    (((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      differentiableAt_id)

theorem D_height (hu : ContDiffAt ℝ 2 u x) (a : E n) : fderiv ℝ (height u) x a =
    -D2 u x a x := by
  have hd := (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hi : DifferentiableAt ℝ (fun y : E n => y) x := differentiableAt_id
  unfold height
  rw [fderiv_fun_sub (hu.differentiableAt (by simp)) (hd.clm_apply hi),
    fderiv_clm_apply hd hi]
  simp [D2]

theorem D_point (hu : ContDiffAt ℝ 2 u x) (a : E n) :
    fderiv ℝ (point u) x a = (fderiv ℝ (gradient u) x a, -D2 u x a x) := by
  have h := (grad_diff hu).hasFDerivAt.prodMk (height_diff hu).hasFDerivAt
  rw [show fderiv ℝ (point u) x = _ from h.fderiv]
  simp [D_height hu]

theorem D_point_normal (hu : ContDiffAt ℝ 2 u x) (a : E n) :
    plane (fderiv ℝ (point u) x a) x = 0 := by
  simp [D_point hu, plane,grad_pair hu]

theorem Cap.grad_injective (hu : Cap R u) (hx : x ∈ disk n R) :
    Function.Injective (fderiv ℝ (gradient u) x) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  by_contra hn
  have hp := hu.pos _ hx a hn
  rw [← grad_pair (hu.reg _ hx),ha,inner_zero_left] at hp
  exact lt_irrefl _ hp

theorem Cap.immersion (hu : Cap R u) (hx : x ∈ disk n R) :
    Function.Injective (fderiv ℝ (point u) x) := by
  intro a b hab
  rw [D_point (hu.reg _ hx),D_point (hu.reg _ hx)] at hab
  exact hu.grad_injective hx (congrArg Prod.fst hab)

theorem D2_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    D2 (u+v) x = D2 u x + D2 v x := by
  have he : fderiv ℝ (u+v) =ᶠ[𝓝 x] fderiv ℝ u + fderiv ℝ v := by
    filter_upwards [hu.eventually (by simp),hv.eventually (by simp)] with z hz hz'
    exact fderiv_add (hz.differentiableAt (by simp)) (hz'.differentiableAt (by simp))
  rw [D2,he.fderiv_eq, fderiv_add
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]

theorem D2_smul (hu : ContDiffAt ℝ 2 u x) (c : ℝ) :
    D2 (c • u) x = c • D2 u x := by
  have he : fderiv ℝ (c • u) =ᶠ[𝓝 x] c • fderiv ℝ u := by
    filter_upwards [hu.eventually (by simp)] with z hz
    exact fderiv_const_smul (hz.differentiableAt (by simp)) c
  rw [D2,he.fderiv_eq, fderiv_const_smul
    ((hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)]

theorem point_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    point (u+v) x = point u x + point v x := by
  apply Prod.ext
  · apply ext_inner_right ℝ
    intro y
    simp [point,inner_add_left,inner_gradient_left,fderiv_add hu hv]
  · simp [point,height,fderiv_add hu hv]
    ring

theorem point_smul (hu : DifferentiableAt ℝ u x) (c : ℝ) :
    point (c • u) x = c • point u x := by
  apply Prod.ext
  · apply ext_inner_right ℝ
    intro y
    simp [point,real_inner_smul_left,inner_gradient_left,fderiv_const_smul hu]
  · simp [point,height,fderiv_const_smul hu]
    ring

theorem Cap.add (hu : Cap R u) (hv : Cap R v) : Cap R (u+v) where
  reg := fun z hz => (hu.reg z hz).add (hv.reg z hz)
  pos := by
    intro z hz a ha
    rw [D2_add (hu.reg z hz) (hv.reg z hz)]
    exact add_pos (hu.pos z hz a ha) (hv.pos z hz a ha)
  robin := by
    intro z hz
    have h := mem_disk.mpr hz.le
    simp [fderiv_add (hu.reg.diff h) (hv.reg.diff h),hu.robin z hz,hv.robin z hz]

theorem Cap.smul (hu : Cap R u) {c : ℝ} (hc : 0 < c) : Cap R (c • u) where
  reg := fun z hz => contDiffAt_const.smul (hu.reg z hz)
  pos := by
    intro z hz a ha
    rw [D2_smul (hu.reg z hz)]
    exact mul_pos hc (hu.pos z hz a ha)
  robin := by
    intro z hz
    simp [fderiv_const_smul (hu.reg.diff (mem_disk.mpr hz.le)),hu.robin z hz]

end CapillaryLp

