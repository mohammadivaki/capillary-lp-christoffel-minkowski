import CapillaryLp.LLNCap

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n k : ℕ} {θ p : ℝ} {φ : E n → ℝ}

theorem SurfaceSolution.graph {Γ : Set (E (n+1))} (h : SurfaceSolution θ k p φ Γ)
    (hn : 0 < n) (hθ : Acute θ) : GraphSolution θ k p φ Γ := by
  obtain ⟨K,ν,hΓ⟩ := h.1
  obtain ⟨u,hc,hs,hg,_⟩ := Wide.affine_of_surface hΓ hn hθ
  exact ⟨(graph_iff_sheet hn hθ).mpr ⟨u,hc,hs,hg⟩,h.2⟩

/-- Theorem 1.1 of arXiv:2512.15464v3. The spherical cap is parametrized by
the closed ball of radius tan θ. The set S is the image of its inverse Gauss map. -/
theorem theorem_1_1 (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) : ∃! S, Realizes θ k p φ S := by
  have hn : 0 < n := by omega
  obtain ⟨Γ,hΓ,hu⟩ := DiskSpace.surface_by_lln hk hkn hp hpk hθ hφ
  obtain ⟨S,hS,rfl⟩ := (graph_iff_realizes hn hθ).mp (hΓ.graph hn hθ)
  refine ⟨S,hS,fun T hT => (ambient n).injective.image_injective ?_⟩
  exact hu _ (((graph_iff_realizes hn hθ).mpr ⟨T,hT,rfl⟩).surface hn hθ)

end CapillaryLp
