import CapillaryLp.GraphNormals
import CapillaryLp.SolidBoundary

/-! # Equivalence of the graph and inverse Gauss descriptions -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

theorem footprint_convex (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    Convex ℝ (footprint R u) := by
  intro x hx y hy a b ha hb he
  have hh := (solid R u).convex ((base_mem hn hR hu).mpr hx)
    ((base_mem hn hR hu).mpr hy) ha hb he
  rw [← map_smul,← map_smul,← map_add] at hh
  apply (base_mem hn hR hu).mp
  convert hh using 2
  simp

theorem Cap.footprint_interior (hu : Cap R u) (hs : Smooth R u) (hR : 0 < R) :
    (interior (footprint R u)).Nonempty := by
  obtain ⟨G,hG⟩ := (hu.potential hs).inverse
  refine ⟨_,(hG.interior_iff (zero_mem_disk n hR.le)).mpr ?_⟩
  rw [disk,interior_closedBall _ hR.ne']
  exact mem_ball_self hR

theorem Cap.grad_boundary (hu : Cap R u) (hs : Smooth R u) (hR : 0 < R)
    (hx : x ∈ disk n R) : gradient u x ∈ frontier (footprint R u) ↔ ‖x‖ = R := by
  obtain ⟨G,hG⟩ := (hu.potential hs).inverse
  rw [footprint,hG.frontier_iff hx,disk,frontier_closedBall _ hR.ne',mem_sphere_zero_iff_norm]

theorem Cap.graph_dual (hn : 0 < n) (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (hs : Smooth (Real.tan θ) u)
    (hG : SmoothInverse (disk n (Real.tan θ)) (gradient u) G) :
    StrictGraph θ (footprint (Real.tan θ) u) (legendre u G) := by
  have hf := hu.potential hs
  refine ⟨hG.legendre_potential hf (footprint_convex hn hθ.tan_pos hu),
    hu.footprint_interior hs hθ.tan_pos,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    rw [hG.legendre_value hx]
    exact neg_nonpos.mpr (hu.height_nn hn hx)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (footprint_compact hu).isClosed.frontier_subset hy
    rw [hG.legendre_value hx,height_boundary hu.robin ((hu.grad_boundary hs hθ.tan_pos hx).mp hy),
      neg_zero]
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := (footprint_compact hu).isClosed.frontier_subset hy
    rw [hG.grad_eq hf hx]
    exact contact_angle hθ.cos_pos ((hu.grad_boundary hs hθ.tan_pos hx).mp hy)

theorem Cap.to_graph (hn : 0 < n) (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (hs : Smooth (Real.tan θ) u) :
    ∃ f, StrictGraph θ (footprint (Real.tan θ) u) f ∧
      graphSurface (footprint (Real.tan θ) u) f = surface (Real.tan θ) u := by
  obtain ⟨G,hG⟩ := (hu.potential hs).inverse
  refine ⟨legendre u G,hu.graph_dual hn hθ hs hG,?_⟩
  rw [graphSurface,footprint,image_image,surface]
  exact image_congr (fun x hx => Prod.ext rfl (by rw [graphPoint,hG.legendre_value hx]; simp [point]))

theorem StrictGraph.dual_cap (h : StrictGraph θ Ω f) (hθ : Acute θ)
    (hG : SmoothInverse Ω (gradient f) G) :
    Cap (Real.tan θ) (legendre f G) ∧ Smooth (Real.tan θ) (legendre f G) := by
  have hc : Convex ℝ (gradient f '' Ω) := by rw [h.grad_image hθ]; exact disk_convex _ _
  have hp := hG.legendre_potential h.potential hc
  rw [h.grad_image hθ] at hp
  refine ⟨⟨fun _ hx => hp.cd2 hx,hp.pos,?_⟩,hp.smooth⟩
  intro y hy
  have hm := mem_disk.mpr hy.le
  rw [← h.grad_image hθ] at hm
  obtain ⟨x,hx,rfl⟩ := hm
  have hz := hG.legendre_height h.potential hx
  rw [height,h.boundary _ ((h.grad_boundary hθ hx).mp hy),neg_zero,sub_eq_zero] at hz
  exact hz.symm

theorem StrictGraph.to_cap (h : StrictGraph θ Ω f) (hθ : Acute θ) :
    ∃ u, Cap (Real.tan θ) u ∧ Smooth (Real.tan θ) u ∧
      surface (Real.tan θ) u = graphSurface Ω f := by
  obtain ⟨G,hG⟩ := h.potential.inverse
  obtain ⟨hc,hs⟩ := h.dual_cap hθ hG
  refine ⟨_,hc,hs,?_⟩
  rw [surface,← h.grad_image hθ,image_image,graphSurface]
  exact image_congr (fun x hx => Prod.ext (hG.grad_eq h.potential hx)
    (hG.legendre_height h.potential hx))

end CapillaryLp

