import CapillaryLp.GraphEnclosure
import CapillaryLp.GraphContact

/-! # The estimates for a capillary hypersurface whose reflection is a graph -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

open scoped Pointwise

variable {Y : E n → E (n+1)} {a : E n} {H : ℝ}


theorem even_graph_image (he : EvenSurface Γ) (hg : Γ = reflectedPoint f '' Ω) :
    Γ = ambient n '' graphSurface Ω f := by
  have hh := even_reflected he hg
  rw [hg]
  ext q
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_,⟨-x,(hh x hx).1,rfl⟩,?_⟩
    rw [reflectedPoint,← map_neg,graphPoint,(hh x hx).2]
    rfl
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨-x,(hh x hx).1,?_⟩
    simp [reflectedPoint,graphPoint,(hh x hx).2,← map_neg]

theorem even_graph_max (hf : GraphSlope R Ω f) (hn : Ω.Nonempty)
    (he : EvenSurface Γ) (hg : Γ = reflectedPoint f '' Ω) :
    0 ∈ Ω ∧ IsGreatest ((fun q => ⟪q,vertical n⟫) '' Γ) (-f 0) ∧
    IsGreatest ((fun x => |f x|) '' Ω) (-f 0) := by
  have hh := even_reflected he hg
  have hz := (even_min hf.convex hh hn.some_mem).1
  rw [hg]
  refine ⟨hz,⟨⟨_,mem_image_of_mem _ hz,reflected_height _ _⟩,?_⟩,
    ⟨⟨_,hz,abs_of_nonpos (hf.nonpos _ hz)⟩,?_⟩⟩
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    simp only [reflected_height]
    exact neg_le_neg (even_min hf.convex hh hx).2
  · rintro _ ⟨x,hx,rfl⟩
    simp only [abs_of_nonpos (hf.nonpos _ hx)]
    exact neg_le_neg (even_min hf.convex hh hx).2

theorem even_graph_inclusion (hθ : Acute θ) (hn : 0 < n)
    (hf : GraphSlope (Real.tan θ) Ω f) (hz : 0 ∈ Ω)
    (he : EvenSurface Γ) (hg : Γ = reflectedPoint f '' Ω) :
    (↑((-f 0 / (Real.tan θ * Real.sin θ)) • Wide.cutBall n θ) : Set (E (n+1))) ⊆
      convexHull ℝ Γ := by
  rw [graph_hull hn hf.compact hf.convex hf.nonpos hf.boundary (even_graph_image he hg),
    Wide.cutBall_acute hn hθ,modelSolid,ConvexBody.coe_smul,coe_solid hn hθ.tan_pos (model_cap n _)]
  rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨_,hf.cone_subset hθ.tan_pos hz
    (model_in_cone n hθ (neg_nonneg.mpr (hf.nonpos _ hz)) ⟨y,hy,rfl⟩),map_smul (ambient n) _ y⟩

/-- Theorem 2.9. The derivative at a boundary point is taken within Ω.
The convex hull is the region between the graph and its base. -/
theorem theorem_2_9_surface (hθ : Acute θ) (hn : 0 < n) (h : CapillaryHypersurface θ Γ ν)
    (hc : IsCompact Ω) (hi : (interior Ω).Nonempty) (hf : ConvexOn ℝ Ω f)
    (hd : ContDiffOn ℝ 1 f Ω) (hb : ∀ x ∈ frontier Ω, f x = 0)
    (hg : -Γ = (fun x => ambient n (x,f x)) '' Ω) :
    (∀ x ∈ Ω, ‖gradientWithin f Ω x‖ ≤ Real.tan θ ∧
      |f x| ≤ infDist x (frontier Ω) * Real.tan θ) ∧
    (EvenSurface Γ → ∃ H, IsGreatest ((fun q => ⟪q,vertical n⟫) '' Γ) H ∧
      IsGreatest ((fun x => |f x|) '' Ω) H ∧ disk n (H / Real.tan θ) ⊆ Ω ∧
      (↑((H / (Real.tan θ * Real.sin θ)) • Wide.cutBall n θ) : Set (E (n+1))) ⊆
        convexHull ℝ Γ) := by
  have hΓ := graph_reflected.mp hg
  have hs := h.graphSlope hθ hc hi hf (hd.differentiableOn one_ne_zero) hb hΓ
  refine ⟨fun _ hx => ⟨hs.grad hθ.tan_pos hx,hs.dist_bound hθ.tan_pos hn hx⟩,fun he => ?_⟩
  obtain ⟨hz,hm,hm'⟩ := even_graph_max hs (hi.mono interior_subset) he hΓ
  exact ⟨_,hm,hm',hs.disk_subset hθ.tan_pos hz,even_graph_inclusion hθ hn hs hz he hΓ⟩


end CapillaryLp

