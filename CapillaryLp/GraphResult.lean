import CapillaryLp.Main

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n k : ℕ} {θ p : ℝ} {φ : E n → ℝ}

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

