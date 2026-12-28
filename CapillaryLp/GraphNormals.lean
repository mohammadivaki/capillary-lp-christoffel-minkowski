import CapillaryLp.Legendre
import CapillaryLp.Graph

/-! # The gradient image of a strictly convex capillary graph -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

/-- A cap given as the graph of −f. Its upward unit normal is (Df,1)/w(Df). -/
structure StrictGraph (θ : ℝ) (Ω : Set (E n)) (f : E n → ℝ) : Prop where
  potential : Potential Ω f
  interior : (interior Ω).Nonempty
  nonpos : ∀ x ∈ Ω, f x ≤ 0
  boundary : ∀ x ∈ frontier Ω, f x = 0
  angle : ∀ x ∈ frontier Ω, (normal (gradient f x)).2 = Real.cos θ

def graphPoint (f : E n → ℝ) (x : E n) : Space n := (x,-f x)
def graphSurface (Ω : Set (E n)) (f : E n → ℝ) := graphPoint f '' Ω

theorem closed_image_ball (hc : IsClosed S) (hi : (interior S).Nonempty) (hR : 0 < R)
    (hs : S ⊆ disk n R) (hf : frontier S ⊆ sphere 0 R) : S = disk n R := by
  obtain ⟨x,hx⟩ := hi
  have hx' := interior_mono hs hx
  rw [disk,interior_closedBall _ hR.ne'] at hx'
  have hb : ball 0 R ⊆ interior S := by
    refine (convex_ball (0:E n) R).isPreconnected.subset_of_closure_inter_subset isOpen_interior
      ⟨x,hx',hx⟩ ?_
    rintro y ⟨hy,hy'⟩
    by_contra hn
    have hh := hf (show y ∈ frontier S from ⟨closure_mono interior_subset hy,hn⟩)
    exact (mem_ball.mp hy').ne (mem_sphere.mp hh)
  have he := closure_minimal (hb.trans interior_subset) hc
  rw [closure_ball _ hR.ne'] at he
  exact Subset.antisymm hs he

namespace StrictGraph

theorem graph (h : StrictGraph θ Ω f) : CapillaryGraph θ Ω f where
  compact := h.potential.compact
  convex := h.potential.convexOn
  diff := fun _ hx => h.potential.diff hx
  nonpos := h.nonpos
  boundary := h.boundary
  angle x hx := by simpa [normal] using h.angle x hx

theorem grad_image (h : StrictGraph θ Ω f) (hθ : Acute θ) :
    gradient f '' Ω = disk n (Real.tan θ) := by
  obtain ⟨G,hG⟩ := h.potential.inverse
  have hc := h.potential.image_compact.isClosed
  refine closed_image_ball hc ?_ hθ.tan_pos ?_ ?_
  · obtain ⟨x,hx⟩ := h.interior
    exact ⟨_,(hG.interior_iff (interior_subset hx)).mpr hx⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact mem_disk.mpr (h.graph.grad hθ hx)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := hc.frontier_subset hy
    exact mem_sphere_zero_iff_norm.mpr (h.graph.rim_grad hθ ((hG.frontier_iff hx).mp hy))

theorem grad_boundary (h : StrictGraph θ Ω f) (hθ : Acute θ) (hx : x ∈ Ω) :
    ‖gradient f x‖ = Real.tan θ ↔ x ∈ frontier Ω := by
  obtain ⟨G,hG⟩ := h.potential.inverse
  have he := hG.frontier_iff hx
  rw [h.grad_image hθ,disk,frontier_closedBall _ hθ.tan_pos.ne',mem_sphere_zero_iff_norm] at he
  exact he

theorem support_point (h : StrictGraph θ Ω f) (hx : x ∈ Ω) :
    IsGreatest ((fun q => plane q (gradient f x)) '' graphSurface Ω f)
      (⟪x,gradient f x⟫ - f x) := by
  refine ⟨⟨_,mem_image_of_mem (graphPoint f) hx,rfl⟩,?_⟩
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  have hh := h.potential.support_le hx hy
  rw [inner_sub_right,real_inner_comm y,real_inner_comm x] at hh
  change ⟪y,gradient f x⟫ + -f y ≤ _
  linarith

end StrictGraph

end CapillaryLp

