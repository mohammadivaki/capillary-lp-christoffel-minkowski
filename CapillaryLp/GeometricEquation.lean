import CapillaryLp.GaussResult
import CapillaryLp.SurfaceSolution
import CapillaryLp.Touch
import CapillaryLp.Noncollapse

/-! # The prescribed curvature equation for supports of locally parametrized surfaces -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

variable {a b l H Q : ℝ}

theorem direction_pole (n : ℕ) : direction (0 : E n) = vertical n := by
  simp [direction,normal,vertical,w_formula]

theorem Supports.height (hs : Supports R Γ s) (hR : 0 < R) :
    IsGreatest ((fun q => ⟪q,vertical n⟫) '' Γ) (s 0) := by
  simpa only [direction_pole] using hs _ (zero_mem_disk n hR.le)

theorem CapillarySurface.robin (h : CapillarySurface θ Γ K ν) (hn : 0 < n) (hθ : Acute θ)
    (hs : Supports (Real.tan θ) Γ s) (hr : C2 (Real.tan θ) s) (hx : ‖x‖ = Real.tan θ) :
    fderiv ℝ s x (mu (Real.tan θ) x) = Real.cot θ * s x := by
  obtain ⟨u,hu,_,rfl,_⟩ := h.parametrization hθ hn
  have he := hs.unique hu.supports
  have hx' := mem_disk.mpr hx.le
  rw [disk_deriv_eq hθ.tan_pos hx' (hr.diff hx') (cd2_diff (support_cd2 (hu.reg _ hx'))) he,
    he hx',support_robin hθ.tan_pos hu hx,Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]

/-- The equation in Section 3, with the capillary boundary condition
deduced from the geometry of the support. -/
structure PrescribedSurface (θ : ℝ) (k : ℕ) (Q : ℝ) (φ s : E n → ℝ)
    (Γ : Set (E (n+1))) : Prop where
  surface : ∃ K ν, CapillarySurface θ Γ K ν
  support : Supports (Real.tan θ) Γ s
  regular : C2 (Real.tan θ) s
  pos : Positive (Real.tan θ) s
  equation : ∀ (x : E n) (hx : x ∈ disk n (Real.tan θ)),
    s x ^ (1-Q) * Matrix.eigenEsymm (raised (gMat x) (tauMat s x))
      (raised_symm _ (tauMat_symm (regular x hx))) k = φ x

theorem PrescribedSurface.spherical (h : PrescribedSurface θ k Q φ s Γ)
    (hn : 0 < n) (hθ : Acute θ) : SphericalEquation θ k Q φ s := by
  obtain ⟨K,ν,hΓ⟩ := h.surface
  refine ⟨h.regular,?_,fun _ hx => hΓ.robin hn hθ h.support h.regular hx⟩
  intro x hx
  rw [← h.equation x hx,← mul_assoc,← Real.rpow_add (h.pos _ hx),
    show Q - 1 + (1 - Q) = 0 by ring,Real.rpow_zero,one_mul]

theorem PrescribedSurface.solves (h : PrescribedSurface θ k Q φ s Γ)
    (hn : 0 < n) (hθ : Acute θ) (hk : k ≤ n) :
    Solves (Real.tan θ) k Q φ (lift s) := by
  obtain ⟨K,ν,hΓ⟩ := h.surface
  have he := h.spherical hn hθ
  have hc := hΓ.lift_cap hθ h.support he
  refine ⟨hc,fun x hx => mul_pos (w_pos x) (h.pos _ hx),fun x hx => ?_⟩
  rw [← sigma_eigen (hc.reg _ hx) hk]
  simpa only [support_lift] using he.equation x hx

theorem PrescribedSurface.even (h : PrescribedSurface θ k Q φ s Γ) (he : EvenSurface Γ) :
    EvenOn (Real.tan θ) (lift s) := by
  intro x hx
  rw [lift,lift,w_neg,h.support.even he _ hx]


end CapillaryLp

