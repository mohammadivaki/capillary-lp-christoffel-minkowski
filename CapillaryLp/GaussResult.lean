import CapillaryLp.GaussCoordinates

/-! # Global representation of the surface, its body and its Gauss map -/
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

namespace CapillarySurface

theorem parametrization (h : CapillarySurface θ Γ K ν) (hθ : Acute θ) (hn : 0 < n) :
    ∃ u : E n → ℝ, Cap (Real.tan θ) u ∧ Smooth (Real.tan θ) u ∧
      Γ = sheet (Real.tan θ) u ∧ K = solid (Real.tan θ) u ∧
      ∀ x ∈ disk n (Real.tan θ), ν (position u x) = direction x := by
  obtain ⟨X,hX,hm,he⟩ := h.gauss_exists hθ
  let u := affineSupport X
  have hv := hX.cap hθ.tan_pos
  have hp (x) (hx : x ∈ disk n (Real.tan θ)) :
      position u x ∈ Γ ∧ ν (position u x) = direction x := by
    rw [position,show point u x = X x from hX.reconstruct hx]
    exact ⟨hm hx,he _ hx⟩
  have hg : Γ = sheet (Real.tan θ) u := by
    apply Subset.antisymm
    · intro q hq
      obtain ⟨x,hx,hx'⟩ := h.normal_mem hθ hq
      exact ⟨_,hx,h.normal_inj hθ (hp _ hx).1 hq ((hp _ hx).2.trans hx')⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact (hp _ hx).1
  refine ⟨u,hv,hX.affine_smooth,hg,?_,fun x hx => (hp x hx).2⟩
  apply ConvexBody.ext
  rw [h.columns_eq hθ,hg,(hv.capillary hX.affine_smooth hn hθ).columns_eq hθ]

theorem support_exists (h : CapillarySurface θ Γ K ν) (hθ : Acute θ) (hn : 0 < n) :
    ∃ s : E n → ℝ, Supports (Real.tan θ) Γ s ∧ Smooth (Real.tan θ) s ∧
      Cap (Real.tan θ) (lift s) := by
  obtain ⟨u,hu,hs,rfl,_⟩ := h.parametrization hθ hn
  exact ⟨support u,hu.supports,fun x hx => (hs _ hx).div
    w_smooth.contDiffAt (w_pos x).ne',by rwa [lift_support]⟩

end CapillarySurface

end CapillaryLp

