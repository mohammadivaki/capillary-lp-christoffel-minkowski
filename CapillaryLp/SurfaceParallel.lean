import CapillaryLp.WideParallel

/-! # Theorem 2.4 for locally parametrized capillary hypersurfaces -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

variable {Y : E n → E (n+1)}

open scoped Pointwise

variable {r t : ℝ} {W : Set (E (n+1))}

/-- The acute-angle case of Theorem 2.4, with the model body in Gauss coordinates. -/
theorem theorem_2_4_surface (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (ht : 0 < t) :
    ∃ L : Solid (n+1), ∃ N : E (n+1) → E (n+1),
      CapillarySurface θ (capillaryOffset θ ν t '' Γ) L N ∧
      (L : Set (E (n+1))) = shiftedParallel K θ t ∩ upperHalf n ∧
      L = K + t • modelSolid n θ ∧ ∀ q ∈ Γ, N (capillaryOffset θ ν t q) = ν q := by
  obtain ⟨hs,hc,_,hnormal⟩ := Wide.theorem_2_4 hn hθ.1 (Wide.of_acute hθ).2 h ht
  exact ⟨_,_,hs,hc,by rw [Wide.cutBall_acute hn hθ],hnormal⟩

end CapillaryLp
