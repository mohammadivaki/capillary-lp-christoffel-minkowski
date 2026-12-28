import CapillaryLp.SurfaceResult

namespace CapillaryLp

open Wide

/-- Theorem 1.1 of arXiv:2512.15464v3. The values of Φ off the cap are arbitrary. -/
theorem theorem_1_1_on_cap {n k : ℕ} {p θ : ℝ} {Φ : E (n+1) → ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (h₀ : 0 < θ) (hπ : θ < Real.pi/2)
    (hΦ : AdmissibleOnCap θ k p Φ) : ∃! Γ, OnCap θ k p Φ Γ :=
  theorem_1_1_by_lln17 hk hkn hp hpk h₀ hπ hΦ

end CapillaryLp
