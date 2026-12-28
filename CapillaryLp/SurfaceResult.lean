import CapillaryLp.GraphResult

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n k : ℕ} {θ p : ℝ} {φ : E n → ℝ}

/-- Theorem 1.1 with the geometric hypotheses imposed in local coordinates.
The datum φ is written in the chart x ↦ (x,1)/w(x) − cos θ eₙ₊₁. -/
theorem theorem_1_1_surface (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) : ∃! Γ, SurfaceSolution θ k p φ Γ :=
  DiskSpace.surface_by_lln hk hkn hp hpk hθ hφ

end CapillaryLp
