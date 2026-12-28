import CapillaryLp.PrescribedCap
import CapillaryLp.SurfaceEstimates

/-! # The uniform estimates of Section 4 in terms of the data on the cap -/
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


open scoped NNReal

theorem PrescribedCap.representative (h : PrescribedCap θ k Q Φ Γ K ν) (hn : 0 < n)
    (hθ : Acute θ) (hk : k ≤ n) (hf : EqOn φ (pull θ Φ) (disk n (Real.tan θ))) :
    ∃ u, Cap (Real.tan θ) u ∧ AffineSupport θ (capSupport θ Γ ν) u ∧
      PrescribedSurface θ k Q φ (support u) Γ := by
  obtain ⟨u,hu,_,_,_,ha,hp⟩ := h.chart hn hθ hk
  exact ⟨u,hu,ha,hp.surface,hp.support,hp.regular,hp.pos,
    fun x hx => (hp.equation x hx).trans (hf hx).symm⟩

theorem extend_two (hθ : Acute θ) (hΦ : ContDiffOn ℝ 2 Φ (unitCap n θ)) :
    ∃ φ, C2 (Real.tan θ) φ ∧ EqOn φ (pull θ Φ) (disk n (Real.tan θ)) := by
  have hh : ContDiffOn ℝ 2 (pull θ Φ) (disk n (Real.tan θ)) :=
    hΦ.comp ((zeta_smooth n _).of_le (by simp)).contDiffOn (zeta_bijective n hθ).mapsTo
  obtain ⟨φ,hφ,he⟩ := extend_disk (m:=2) hθ.tan_pos hh
  exact ⟨φ,fun _ _ => hφ.contDiffAt,he⟩

theorem lemma_4_1 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : p < k+1) (hΦ : ContDiffOn ℝ 2 Φ (unitCap n θ))
    (hpos : ∀ q ∈ unitCap n θ, 0 < Φ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q ∈ Icc 1 p, ∀ Γ K ν, PrescribedCap θ k Q Φ Γ K ν →
      EvenSurface Γ → ∀ q ∈ unitCap n θ, roundSigma θ 1 (capSupport θ Γ ν) q ≤ C := by
  obtain ⟨φ,hφ,he⟩ := extend_two hθ hΦ
  have hφ' : Positive (Real.tan θ) φ := fun _ hx =>
    (he hx).symm ▸ hpos _ ((zeta_bijective n hθ).mapsTo hx)
  obtain ⟨C,hC,hb⟩ := lemma_4_1_surface hθ hk hkn hp hφ hφ'
  refine ⟨C,hC,fun Q hQ Γ K ν h hu q hq => ?_⟩
  obtain ⟨u,hc,ha,hs⟩ := h.representative (by omega) hθ hkn.le he
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  have h₁ : 1 ≤ n := by omega
  rw [ha.sigma_eq hθ hx (hc.reg _ hx) h₁,← sigma_eigen (hc.reg _ hx) h₁]
  exact hb _ hQ _ _ hs hu _ hx

/-- All derivatives through order m in the affine chart are uniformly bounded.
The same constant bounds their Hölder seminorms for every exponent in [0,1]. -/
theorem proposition_4_2 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : p < k+1) (hΦ : ContDiffOn ℝ ∞ Φ (unitCap n θ))
    (hpos : ∀ q ∈ unitCap n θ, 0 < Φ q) (m : ℕ) :
    ∃ B : ℝ≥0, 0 < B ∧ ∀ Q ∈ Icc 1 p, ∀ Γ K ν, PrescribedCap θ k Q Φ Γ K ν →
      EvenSurface Γ → ∀ α : ℝ≥0, α ≤ 1 →
        DerivativeBounds (Real.tan θ) α B m (pull θ (capSupport θ Γ ν)) := by
  obtain ⟨φ,hφ,he⟩ := extend_pull hθ hΦ
  have hφ' : Positive (Real.tan θ) φ := fun _ hx =>
    (he hx).symm ▸ hpos _ ((zeta_bijective n hθ).mapsTo hx)
  obtain ⟨B,hB,hb⟩ := proposition_4_2_surface hθ hk hkn hp hφ hφ' m
  refine ⟨B,hB,fun Q hQ Γ K ν h hu α hα => ?_⟩
  obtain ⟨_,_,ha,hs⟩ := h.representative (by omega) hθ hkn.le he
  exact (hb _ hQ _ _ hs hu _ hα).congr ha.value


end Wide

end CapillaryLp

