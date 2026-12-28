import CapillaryLp.ChangeSigma
import CapillaryLp.GeometricHeight

/-! # The prescribed equation of Section 3 on the translated cap -/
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

variable {a₁ b₁ c₁ : E n} {U : Fin n → E (n+1) → ℝ}

variable {l H Q : ℝ}


structure PrescribedCap (θ : ℝ) (k : ℕ) (Q : ℝ) (Φ : E (n+1) → ℝ)
    (Γ : Set (E (n+1))) (K : Solid (n+1)) (ν : E (n+1) → E (n+1)) : Prop where
  surface : CapillarySurface θ Γ K ν
  positive : ∀ q ∈ unitCap n θ, 0 < capSupport θ Γ ν q
  equation : ∀ q ∈ unitCap n θ, capSupport θ Γ ν q ^ (1-Q) *
    roundSigma θ k (capSupport θ Γ ν) q = Φ q

def BoundedOnCap (θ l H : ℝ) (Φ : E (n+1) → ℝ) : Prop :=
  ∀ q ∈ unitCap n θ, l ≤ Φ q ∧ Φ q ≤ H

theorem BoundedOnCap.pull (hb : BoundedOnCap θ l H Φ) (hθ : Acute θ) :
    Between (Real.tan θ) l H (Wide.pull θ Φ) :=
  fun _ hx => hb _ ((zeta_bijective n hθ).mapsTo hx)

theorem PrescribedCap.chart (h : PrescribedCap θ k Q Φ Γ K ν) (hn : 0 < n)
    (hθ : Acute θ) (hk : k ≤ n) :
    ∃ u, Cap (Real.tan θ) u ∧ Smooth (Real.tan θ) u ∧ Γ = sheet (Real.tan θ) u ∧
      K = solid (Real.tan θ) u ∧ AffineSupport θ (capSupport θ Γ ν) u ∧
        PrescribedSurface θ k Q (pull θ Φ) (support u) Γ := by
  obtain ⟨u,hu,hs,hg,he,ha⟩ := affine_of_surface h.surface hn hθ
  have hh := (zeta_bijective n hθ).mapsTo
  refine ⟨u,hu,hs,hg,he,ha,⟨_,_,h.surface⟩,hg.symm ▸ hu.supports,
    fun _ hx => support_cd2 (hu.reg _ hx),fun x hx => ?_,fun x hx => ?_⟩
  · rw [ha.value hx]; exact h.positive _ (hh hx)
  · rw [sigma_eigen (hu.reg _ hx) hk,ha.value hx,← ha.sigma_eq hθ hx (hu.reg _ hx) hk]
    exact h.equation _ (hh hx)

theorem PrescribedCap.solves (h : PrescribedCap θ k Q Φ Γ K ν) (hn : 0 < n)
    (hθ : Acute θ) (hk : k ≤ n) :
    ∃ u, Solves (Real.tan θ) k Q (pull θ Φ) u ∧ Smooth (Real.tan θ) u ∧
      EqOn (support u) (pull θ (capSupport θ Γ ν)) (disk n (Real.tan θ)) ∧
      Γ = sheet (Real.tan θ) u ∧ K = solid (Real.tan θ) u := by
  obtain ⟨u,_,hs,hg,he,ha,hp⟩ := h.chart hn hθ hk
  exact ⟨u,by simpa only [lift_support] using hp.solves hn hθ hk,hs,ha.value,hg,he⟩

theorem prescribed_iff (hΓ : CapillarySurface θ Γ K ν) (hn : 0 < n) (hθ : Acute θ)
    (hk : k ≤ n) (hp : ∀ q ∈ unitCap n θ, 0 < capSupport θ Γ ν q) :
    PrescribedCap θ k Q Φ Γ K ν ↔ CapEquation θ k Q Φ (capSupport θ Γ ν) := by
  have he : EqOn (pull θ Φ) (pull θ Φ) (disk n (Real.tan θ)) := fun _ _ => rfl
  constructor
  · intro h
    obtain ⟨u,_,_,_,_,ha,hp⟩ := h.chart hn hθ hk
    exact (cap_equation_iff hθ hp.regular ha.value he).mpr (hp.spherical hn hθ)
  · intro h
    obtain ⟨u,hu,_,_,_,ha⟩ := affine_of_surface hΓ hn hθ
    have hc : C2 (Real.tan θ) (support u) := fun _ hx => support_cd2 (hu.reg _ hx)
    have hh := (cap_equation_iff hθ hc ha.value he).mp h
    refine ⟨hΓ,hp,fun q hq => ?_⟩
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    have hg := hh.equation x hx
    rw [sigma_eigen (hu.reg _ hx) hk,ha.value hx] at hg
    rw [ha.sigma_eq hθ hx (hu.reg _ hx) hk,hg]
    unfold pull
    rw [Function.comp_apply,Function.comp_apply,← mul_assoc,← Real.rpow_add (hp _ hq),
      show 1-Q+(Q-1) = 0 by ring,Real.rpow_zero,one_mul]


end Wide

end CapillaryLp

