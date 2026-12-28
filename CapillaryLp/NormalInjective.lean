import CapillaryLp.NormalRange

/-! # The general Gauss bijection in acute-angle coordinates -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

theorem CapillarySurface.normal_inj (h : CapillarySurface θ Γ K ν) (hθ : Acute θ) :
    InjOn ν Γ := Wide.normal_inj h (Wide.of_acute hθ)

theorem CapillarySurface.support_mem (h : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hd : d ∈ normalCap n (Real.tan θ)) (hs : d ∈ supportingNormals K q) : q ∈ Γ := by
  obtain ⟨hu,hh⟩ := (mem_normalCap hθ).mp hd
  exact (Wide.contact h (Wide.of_acute hθ) hs hu (fun _ => hh)).1


end CapillaryLp

