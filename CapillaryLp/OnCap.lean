import CapillaryLp.CapOperators
import CapillaryLp.EndpointResult

/-! # The capillary Lp Christoffel–Minkowski problem on the translated cap -/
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

namespace Wide

variable {a b z w₀ : E (n+1)} {c : ℝ} {D : Set (E (n+1))}

open Steiner

variable {Z : E n → E (n+1)}

variable {j : ℕ} {u₀ : Space n}

variable {Φ Ψ σ : E (n+1) → ℝ}


/-- The unknown Γ is a subset of the closed upper half-space. The normal
and its inverse enter the equation through Definition 2.2. -/
def OnCap (θ : ℝ) (k : ℕ) (p : ℝ) (Φ : E (n+1) → ℝ) (Γ : Set (E (n+1))) : Prop :=
  EvenSurface Γ ∧ ∃ K ν, CapillarySurface θ Γ K ν ∧
    CapEquation θ k p Φ (capSupport θ Γ ν)

theorem onCap_iff (hθ : Acute θ) (hf : EqOn φ (pull θ Φ) (disk n (Real.tan θ))) :
    OnCap θ k p Φ Γ ↔ SurfaceSolution θ k p φ Γ := by
  constructor
  · rintro ⟨he,K,ν,hΓ,hh⟩
    obtain ⟨s,hs,hh'⟩ := extend_pull hθ (support_smooth hΓ (of_acute hθ))
    refine ⟨⟨K,ν,hΓ⟩,he,s,?_,(cap_equation_iff hθ hs.reg hh' hf).mp hh⟩
    intro x hx
    rw [hh' hx]
    exact support_pull hΓ hθ x hx
  · rintro ⟨⟨K,ν,hΓ⟩,he,s,hs,hh⟩
    exact ⟨he,K,ν,hΓ,(cap_equation_iff hθ hh.regular (hs.unique (support_pull hΓ hθ)) hf).mpr hh⟩

/-- The equation holds for the support computed from any outer normal
and enclosed convex body for the same hypersurface. -/
theorem OnCap.equation (h : OnCap θ k p Φ Γ) (hθ : Acute θ)
    (hΓ : CapillarySurface θ Γ K ν) : CapEquation θ k p Φ (capSupport θ Γ ν) := by
  obtain ⟨_,_,s,hs,hh⟩ := (onCap_iff (k:=k) (p:=p) hθ
    (show EqOn (pull θ Φ) (pull θ Φ) (disk n (Real.tan θ)) from fun _ _ => rfl)).mp h
  exact (cap_equation_iff hθ hh.regular (hs.unique (support_pull hΓ hθ)) (fun _ _ => rfl)).mpr hh

theorem onCap_exists_unique (hk : 1 ≤ k) (hkn : k < n) (hp : 1 ≤ p) (hpk : p < k+1)
    (hθ : Acute θ) (hΦ : AdmissibleOnCap θ k p Φ) : ∃! Γ, OnCap θ k p Φ Γ := by
  obtain ⟨φ,hφ,he⟩ := hΦ.extend hθ
  obtain ⟨Γ,hΓ,hu⟩ := admissible_surface hk hkn hp hpk hθ hφ
  exact ⟨Γ,(onCap_iff hθ he).mpr hΓ,fun Λ hΛ => hu Λ ((onCap_iff hθ he).mp hΛ)⟩


end Wide

end CapillaryLp


namespace CapillaryLp

open Wide

/-- The alternative proof of Theorem 1.1 by continuity from the model cap. -/
theorem theorem_1_1_by_continuity {n k : ℕ} {p θ : ℝ} {Φ : E (n+1) → ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (h₀ : 0 < θ) (hπ : θ < Real.pi/2)
    (hΦ : AdmissibleOnCap θ k p Φ) : ∃! Γ, OnCap θ k p Φ Γ :=
  onCap_exists_unique hk hkn hp.le hpk ⟨h₀,hπ⟩ hΦ

end CapillaryLp
