import CapillaryLp.ConstructSurface
import CapillaryLp.GraphResult

/-! # The capillary Lp Christoffel–Minkowski theorem for hypersurfaces -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

/-- The unknown is a subset of Euclidean space. Its regularity and curvature
are specified in local charts. The support function is defined by a maximum. -/
def SurfaceSolution (θ : ℝ) (k : ℕ) (p : ℝ) (φ : E n → ℝ) (Γ : Set (E (n+1))) : Prop :=
  (∃ K ν, CapillarySurface θ Γ K ν) ∧ EvenSurface Γ ∧
    ∃ s, Supports (Real.tan θ) Γ s ∧ SphericalEquation θ k p φ s

theorem GraphSolution.surface (h : GraphSolution θ k p φ Γ) (hn : 0 < n) (hθ : Acute θ) :
    SurfaceSolution θ k p φ Γ := by
  obtain ⟨u,hc,hs,he⟩ := (graph_iff_sheet hn hθ).mp h.1
  refine ⟨?_,h.2⟩
  rw [he]
  exact ⟨_,_,hc.capillary hs hn hθ⟩

theorem SurfaceSolution.solves (h : SurfaceSolution θ k p φ Γ) (hn : 0 < n)
    (hθ : Acute θ) (hk : k ≤ n) :
    ∃ u, Solves (Real.tan θ) k p φ u ∧ EvenOn (Real.tan θ) u ∧ Γ = sheet (Real.tan θ) u := by
  obtain ⟨⟨K,ν,hΓ⟩,he,s,hs,hp⟩ := h
  have hc := hΓ.lift_cap hθ hs hp
  have hh := hΓ.recover hθ hc.reg hc.robin (by rwa [support_lift])
  have hu := (hc.even_iff hθ.tan_pos).mp (hh ▸ he)
  refine ⟨_,⟨hc,fun _ hx => hc.support_pos hn hθ.tan_pos hu hx,?_⟩,hu,hh⟩
  intro x hx
  rw [← sigma_eigen (hc.reg _ hx) hk]
  simpa only [support_lift] using hp.equation x hx

theorem SurfaceSolution.unique {Λ : Set (E (n+1))}
    (h : SurfaceSolution θ k p φ Γ) (h' : SurfaceSolution θ k p φ Λ)
    (hn : 0 < n) (hθ : Acute θ) (hk : k ≤ n) (hp : 1 < p) (hpk : p < k+1) :
    Γ = Λ := by
  obtain ⟨u,hu,_,rfl⟩ := h.solves hn hθ hk
  obtain ⟨v,hv,_,rfl⟩ := h'.solves hn hθ hk
  rw [sheet_image,sheet_image,(hu.unique_surface hv hn hθ.tan_pos hk hp hpk).1]

/-- Theorem 1.1 with the geometric hypotheses imposed in local coordinates.
The datum φ is written in the chart x ↦ (x,1)/w(x) − cos θ eₙ₊₁. -/
theorem theorem_1_1_surface (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) : ∃! Γ, SurfaceSolution θ k p φ Γ := by
  have hn : 0 < n := by omega
  obtain ⟨Γ,hΓ,_⟩ := theorem_1_1_graph hk hkn hp hpk hθ hφ
  have hs := hΓ.surface hn hθ
  exact ⟨Γ,hs,fun _ h => h.unique hs hn hθ hkn.le hp hpk⟩

end CapillaryLp

