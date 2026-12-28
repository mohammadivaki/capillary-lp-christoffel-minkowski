import CapillaryLp.Hessian
import Mathlib.Analysis.Calculus.TangentCone.Real

/-! # Derivatives on the closed ball -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

theorem disk_unique (n : ℕ) (hR : 0 < R) : UniqueDiffOn ℝ (disk n R) :=
  uniqueDiffOn_convex (disk_convex n R)
    ⟨0,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hR)⟩

theorem disk_deriv_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E n → F} (hR : 0 < R) (hx : x ∈ disk n R)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (h : EqOn f g (disk n R)) :
    fderiv ℝ f x = fderiv ℝ g x :=
  (disk_unique n hR _ hx).eq hf.hasFDerivAt.hasFDerivWithinAt
    (hg.hasFDerivAt.hasFDerivWithinAt.congr h (h hx))

theorem disk_gradient_eq (hR : 0 < R) (hx : x ∈ disk n R)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (h : EqOn u v (disk n R)) :
    gradient u x = gradient v x := by
  apply ext_inner_right ℝ
  intro a
  rw [inner_gradient_left,inner_gradient_left,disk_deriv_eq hR hx hu hv h]

theorem disk_Hess_eq (hR : 0 < R) (hu : C2 R u) (hv : C2 R v) (h : EqOn u v (disk n R)) :
    EqOn (Hess u) (Hess v) (disk n R) := by
  intro x hx
  have he := disk_deriv_eq hR hx (hu.diffD hx) (hv.diffD hx)
    (fun _ hy => disk_deriv_eq hR hy (hu.diff hy) (hv.diff hy) h)
  ext i j
  rw [Hess_apply,Hess_apply,D2,D2,he]

theorem disk_point_eq (hR : 0 < R) (hu : C2 R u) (hv : C2 R v) (h : EqOn u v (disk n R)) :
    EqOn (point u) (point v) (disk n R) := by
  intro x hx
  rw [point,point,disk_gradient_eq hR hx (hu.diff hx) (hv.diff hx) h,
    height,height,h hx,disk_deriv_eq hR hx (hu.diff hx) (hv.diff hx) h]

theorem disk_surface_eq (hR : 0 < R) (hu : C2 R u) (hv : C2 R v) (h : EqOn u v (disk n R)) :
    surface R u = surface R v :=
  image_congr (disk_point_eq hR hu hv h)

theorem disk_body_eq (h : EqOn u v (disk n R)) : body R u = body R v := by
  ext z
  exact and_congr_right fun _ => forall_congr' fun x => forall_congr' fun hx => by rw [h hx]

theorem disk_eq_of_ball_eq {F : Type*} [TopologicalSpace F] [T2Space F]
    {f g : E n → F} (hR : 0 < R) (hf : ContinuousOn f (disk n R)) (hg : ContinuousOn g (disk n R))
    (h : EqOn f g (ball 0 R)) : EqOn f g (disk n R) := by
  have hc : IsClosed (disk n R ∩ {x | f x = g x}) :=
    IsClosed.isClosed_eq (disk_compact n R).isClosed hf hg
  have hs : ball (0 : E n) R ⊆ disk n R ∩ {x | f x = g x} :=
    fun _ hx => ⟨ball_subset_closedBall hx,h hx⟩
  have hm := closure_minimal hs hc
  rw [closure_ball _ hR.ne'] at hm
  exact fun _ hx => (hm hx).2

theorem even_grad (hR : 0 < R) (hu : C2 R u) (he : EvenOn R u) (hx : x ∈ disk n R) :
    gradient u (-x) = -gradient u x := by
  have hx' : -x ∈ disk n R := by simpa using hx
  have hd := (hu.diff hx').hasFDerivAt.comp x (hasFDerivAt_id x).neg
  have h : fderiv ℝ u x = _ :=
    (disk_unique n hR _ hx).eq (hu.diff hx).hasFDerivAt.hasFDerivWithinAt
      (hd.hasFDerivWithinAt.congr (fun z hz => (he z hz).symm) (he x hx).symm)
  apply ext_inner_right ℝ
  intro y
  rw [inner_neg_left,inner_gradient_left,inner_gradient_left,h]
  simp

theorem even_point (hR : 0 < R) (hu : C2 R u) (he : EvenOn R u) (hx : x ∈ disk n R) :
    point u (-x) = (-(point u x).1,(point u x).2) := by
  simp only [point,height,even_grad hR hu he hx,he _ hx,← inner_gradient_left,
    inner_neg_left,inner_neg_right,neg_neg]


end CapillaryLp

