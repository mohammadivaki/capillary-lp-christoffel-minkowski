import CapillaryLp.Angle
import CapillaryLp.Metric
import CapillaryLp.Disk
import CapillaryLp.Solid

/-! # Reconstruction from the inverse Gauss map -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {X : E n → Space n}

def reflection (z : Space n) : Space n := (-z.1,z.2)

def Smooth {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (R : ℝ) (f : E n → F) : Prop := ∀ x ∈ disk n R, ContDiffAt ℝ ∞ f x

theorem Smooth.reg (hu : Smooth R u) : C2 R u :=
  fun _ hx => (hu _ hx).of_le (by simp)

theorem Smooth.point (hu : Smooth R u) : Smooth R (point u) := by
  intro x hx
  let L : (E n →L[ℝ] ℝ) ≃ₗᵢ[ℝ] E n := (InnerProductSpace.toDual ℝ _).symm
  have hd := (hu x hx).fderiv_right (m := ∞) (by simp)
  have hg : ContDiffAt ℝ ∞ (gradient u) x := L.contDiff.contDiffAt.comp x hd
  exact hg.prodMk ((hu x hx).sub (hd.clm_apply contDiffAt_id))

/-- The inverse Gauss parametrization, with prescribed normal (x,1)/w(x). -/
structure Gauss (R : ℝ) (X : E n → Space n) : Prop where
  smooth : Smooth R X
  orthogonal : ∀ x ∈ disk n R, ∀ a, dot (fderiv ℝ X x a) (normal x) = 0
  second : ∀ x ∈ disk n R, ∀ a, a ≠ 0 → 0 < dot (fderiv ℝ X x a) (fderiv ℝ normal x a)
  rim : ∀ x, ‖x‖ = R → (X x).2 = 0

def affineSupport (X : E n → Space n) (x : E n) := plane (X x) x

theorem Cap.gauss (hu : Cap R u) (hs : Smooth R u) : Gauss R (point u) where
  smooth := hs.point
  orthogonal := fun _ hx => dot_tangent (hu.reg _ hx)
  second := fun _ hx _ ha => hu.second_form_pos hx ha
  rim := fun _ hx => height_boundary hu.robin hx

theorem Gauss.affine_smooth (h : Gauss R X) : Smooth R (affineSupport X) :=
  fun x hx => (((h.smooth x hx).fst).inner ℝ contDiffAt_id).add (h.smooth x hx).snd

theorem Gauss.affine_D (h : Gauss R X) (hx : x ∈ disk n R) (a : E n) :
    fderiv ℝ (affineSupport X) x a = ⟪(X x).1,a⟫ := by
  have hd := (h.smooth _ hx).differentiableAt (by simp)
  have h0 := h.orthogonal x hx a
  rw [dot_normal,div_eq_zero_iff,or_iff_left (w_pos x).ne',plane] at h0
  have hi : DifferentiableAt ℝ (fun y : E n => y) x := differentiableAt_id
  unfold affineSupport plane
  rw [fderiv_fun_add (hd.fst.inner ℝ hi) hd.snd]
  change fderiv ℝ (fun y => ⟪(X y).1,y⟫) x a + fderiv ℝ (fun y => (X y).2) x a = _
  rw [fderiv_inner_apply ℝ hd.fst hi,hd.hasFDerivAt.fst.fderiv,hd.hasFDerivAt.snd.fderiv]
  simp
  linarith

theorem Gauss.reconstruct (h : Gauss R X) :
    EqOn (point (affineSupport X)) X (disk n R) := by
  intro x hx
  apply Prod.ext
  · apply ext_inner_right ℝ
    intro a
    exact inner_gradient_left.trans (h.affine_D hx a)
  · change height (affineSupport X) x = _
    rw [height,h.affine_D hx]
    simp [affineSupport,plane]

theorem Gauss.cap (h : Gauss R X) (hR : 0 < R) : Cap R (affineSupport X) where
  reg := h.affine_smooth.reg
  pos := by
    intro x hx a ha
    have he := disk_deriv_eq hR hx ((h.affine_smooth.point _ hx).differentiableAt (by simp))
      ((h.smooth _ hx).differentiableAt (by simp)) h.reconstruct
    have hp := h.second x hx a ha
    rw [← he,second_form (h.affine_smooth.reg _ hx)] at hp
    exact (div_pos_iff_of_pos_right (w_pos x)).mp hp
  robin := by
    intro x hx
    have he := congrArg Prod.snd (h.reconstruct (mem_disk.mpr hx.le))
    change height (affineSupport X) x = _ at he
    rw [h.rim _ hx,height,sub_eq_zero] at he
    exact he.symm

theorem Gauss.image (h : Gauss R X) : surface R (affineSupport X) = X '' disk n R :=
  image_congr h.reconstruct

theorem affine_even (he : ∀ x ∈ disk n R, X (-x) = reflection (X x)) :
    EvenOn R (affineSupport X) := by
  intro x hx
  simp [affineSupport,he _ hx,reflection,plane]

theorem Gauss.above (h : Gauss R X) (hn : 0 < n) (hR : 0 < R) (hx : ‖x‖ < R) :
    0 < (X x).2 := by
  rw [← h.reconstruct (mem_disk.mpr hx.le)]
  exact (h.cap hR).height_pos hn hx

theorem support_contact
    (hx : x ∈ disk n R) {z : Space n} (hz : z ∈ body R (affineSupport X)) :
    dot z (normal x) ≤ dot (X x) (normal x) := by
  rw [dot_normal,dot_normal]
  exact div_le_div_of_nonneg_right (hz.2 x hx) (w_pos x).le


end CapillaryLp

