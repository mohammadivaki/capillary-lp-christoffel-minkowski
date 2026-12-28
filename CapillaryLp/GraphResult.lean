import CapillaryLp.GeometricSupport
import CapillaryLp.Main

/-! # The capillary Lp Christoffel–Minkowski theorem for graphs -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

/-- The surface is the graph of −f over a compact convex domain. Its support
is the maximum of the scalar product in each direction of the spherical cap. -/
def GraphSolution (θ : ℝ) (k : ℕ) (p : ℝ) (φ : E n → ℝ) (Γ : Set (E (n+1))) : Prop :=
  (∃ Ω f, StrictGraph θ Ω f ∧ Γ = ambient n '' graphSurface Ω f) ∧
  EvenSurface Γ ∧ ∃ s, Supports (Real.tan θ) Γ s ∧ SphericalEquation θ k p φ s

theorem graph_iff_sheet (hn : 0 < n) (hθ : Acute θ) :
    (∃ Ω f, StrictGraph θ Ω f ∧ Γ = ambient n '' graphSurface Ω f) ↔
      ∃ u, Cap (Real.tan θ) u ∧ Smooth (Real.tan θ) u ∧ Γ = sheet (Real.tan θ) u := by
  constructor
  · rintro ⟨Ω,f,hf,rfl⟩
    obtain ⟨u,hc,hs,he⟩ := hf.to_cap hθ
    exact ⟨u,hc,hs,by rw [sheet_image,he]⟩
  · rintro ⟨u,hc,hs,rfl⟩
    obtain ⟨f,hf,he⟩ := hc.to_graph hn hθ hs
    exact ⟨_,f,hf,by rw [sheet_image,he]⟩

theorem GeometricSolution.spherical (h : GeometricSolution θ k p φ X) :
    SphericalEquation θ k p φ (sphericalSupport X) :=
  ⟨fun _ hx => h.gauss.support_cd2 hx,h.equation,h.robin⟩

theorem graph_iff_realizes (hn : 0 < n) (hθ : Acute θ) :
    GraphSolution θ k p φ Γ ↔ ∃ S, Realizes θ k p φ S ∧ Γ = ambient n '' S := by
  rw [GraphSolution,graph_iff_sheet hn hθ]
  constructor
  · rintro ⟨⟨u,hc,hs,rfl⟩,he,s,ht,heq⟩
    have hu := (hc.even_iff hθ.tan_pos).mp he
    have hh := heq.congr hθ (f:=support u) (fun _ hx => support_cd2 (hc.reg _ hx))
      (ht.unique hc.supports)
    have hX : GeometricSolution θ k p φ (point u) := by
      refine ⟨hc.gauss hs,fun _ hx => even_point hθ.tan_pos hc.reg hu hx,?_,?_⟩
      · intro x hx
        simpa only [sphericalSupport,affineSupport_point] using hh.equation x hx
      · intro x hx
        rw [sphericalSupport,affineSupport_point]
        exact hh.robin x hx
    exact ⟨_,⟨point u,hX,rfl⟩,sheet_image _ _⟩
  · rintro ⟨_,⟨X,h,rfl⟩,rfl⟩
    have hc := h.gauss.cap hθ.tan_pos
    rw [← h.gauss.image,← sheet_image]
    exact ⟨⟨_,hc,h.gauss.affine_smooth,rfl⟩,(hc.even_iff hθ.tan_pos).mpr (affine_even h.even),
      _,hc.supports,h.spherical⟩

/-- Theorem 1.1 with the unknown surface specified by an arbitrary smooth,
strictly convex capillary graph in Euclidean space. -/
theorem theorem_1_1_graph (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) : ∃! Γ, GraphSolution θ k p φ Γ := by
  have hn : 0 < n := by omega
  obtain ⟨S,hS,h⟩ := theorem_1_1 hk hkn hp hpk hθ hφ
  refine ⟨_,(graph_iff_realizes hn hθ).mpr ⟨S,hS,rfl⟩,?_⟩
  intro Γ hΓ
  obtain ⟨T,hT,rfl⟩ := (graph_iff_realizes hn hθ).mp hΓ
  rw [h T hT]

end CapillaryLp

