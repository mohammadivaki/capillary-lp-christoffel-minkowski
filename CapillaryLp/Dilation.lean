import CapillaryLp.GradientImage
import CapillaryLp.SupportBounds

/-! # Rescaling around the pole -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {r : ℝ}

def rescale (r : ℝ) (u : E n → ℝ) (x : E n) := r⁻¹ * u (r • x)

theorem rescale_cd (hu : ContDiffAt ℝ 2 u (r • x)) :
    ContDiffAt ℝ 2 (rescale r u) x :=
  contDiffAt_const.mul (hu.comp x (show ContDiffAt ℝ 2 (fun y : E n => r • y) x by fun_prop))

theorem rescale_grad (hr : 0 < r) (hu : DifferentiableAt ℝ u (r • x)) :
    gradient (rescale r u) x = gradient u (r • x) := by
  apply ext_inner_right ℝ
  intro a
  have hd := (hu.hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)).const_smul r⁻¹
  rw [inner_gradient_left,inner_gradient_left,show fderiv ℝ (rescale r u) x = _ from hd.fderiv]
  simp [hr.ne']

theorem rescale_D2 (hr : 0 < r) (hu : ContDiffAt ℝ 2 u (r • x)) (a b : E n) :
    D2 (rescale r u) x a b = r * D2 u (r • x) a b := by
  have he : gradient (rescale r u) =ᶠ[𝓝 x] fun y => gradient u (r • y) := by
    have hc : ContinuousAt (fun y : E n => r • y) x := by fun_prop
    filter_upwards [hc.eventually (hu.eventually (by simp))] with y hy
    exact rescale_grad hr (cd2_diff hy)
  have hd := (grad_diff hu).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul r)
  rw [← grad_pair (rescale_cd hu),he.fderiv_eq,← grad_pair hu]
  rw [show fderiv ℝ (fun y => gradient u (r • y)) x = _ from hd.fderiv]
  simp [real_inner_smul_left]

theorem rescale_Hess (hr : 0 < r) (hu : ContDiffAt ℝ 2 u (r • x)) :
    Hess (rescale r u) x = r • Hess u (r • x) := by
  ext i j
  rw [Hess_apply,rescale_D2 hr hu,Matrix.smul_apply,Hess_apply]
  rfl

theorem Strict.rescale (hu : Strict R u) (hR : 0 < R) (hr : 0 < r) (hr' : r ≤ 1) :
    Strict R (rescale r u) where
  reg := fun _ hx => rescale_cd (hu.reg _ (along_mem' hR.le hx ⟨hr.le,hr'⟩))
  pos := by
    intro x hx a ha
    have hy := along_mem' hR.le hx (show r ∈ Icc (0:ℝ) 1 from ⟨hr.le,hr'⟩)
    rw [rescale_D2 hr (hu.reg _ hy)]
    exact mul_pos hr (hu.pos _ hy _ ha)

theorem rescale_error (hn : 0 < n) (hu : Cap R u) (hx : x ∈ disk n R)
    (hr : 0 < r) (hr' : r ≤ 1) :
    u x ≤ rescale r u x ∧ rescale r u x - u x ≤ u 0 / r := by
  obtain ⟨hl,hh⟩ := hu.dilate hn hx hr hr'
  have hR := (norm_nonneg _).trans (mem_disk.mp hx)
  have hp := hu.height_nn hn (zero_mem_disk n hR)
  rw [height_zero] at hp
  rw [rescale,← div_eq_inv_mul,le_div_iff₀ hr,sub_le_iff_le_add,div_le_iff₀ hr]
  constructor
  · linarith
  · rw [add_mul,div_mul_cancel₀ _ hr.ne']
    linarith only [hh,mul_nonneg hr.le hp]


end CapillaryLp

