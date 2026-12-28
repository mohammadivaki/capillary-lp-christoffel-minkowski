import CapillaryLp.ChartVolume

/-! # The elementary symmetric functions and the density on the translated cap -/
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

open Matrix ConvexBody

variable {A B : Fin n → Mat n} {C : Fin n → Solid (n+1)}


theorem md_change (k : ℕ) {M L T A B : Mat n} (hl : L.PosDef) (ht : T.det ≠ 0)
    (he : M = Tᵀ * L * T) (hf : A = Tᵀ * B * T) :
    md k A M / M.det = md k B L / L.det := by
  have hh : copies n k A M = fun i => Tᵀ * copies n k B L i * T := by
    funext i
    unfold copies
    split <;> assumption
  rw [md,hh,mixedDiscriminant_mul_left_right,md,he,det_mul,det_mul,det_transpose]
  have hp := hl.det_pos
  field_simp

theorem AffineSupport.sigma_eq (hu : AffineSupport θ σ u) (hθ : Acute θ)
    (hx : x ∈ disk n (Real.tan θ)) (hr : ContDiffAt ℝ 2 u x) (hk : k ≤ n) :
    roundSigma θ k σ (zeta (Real.tan θ) x) = sigma k u x := by
  rw [← sigma_eigen hr hk,raised_esymm (gMat_pos x) (tauMat_symm (support_cd2 hr)) hk,
    roundSigma,mul_div_assoc,mul_div_assoc,md_change k (metricMatrix_pos θ _)
      (changeMatrix_det hθ x) (changeChart_metric hθ x) (hu.tensor x hx)]

theorem affine_of_surface (h : CapillarySurface θ Γ K ν) (hn : 0 < n) (hθ : Acute θ) :
    ∃ u, Cap (Real.tan θ) u ∧ Smooth (Real.tan θ) u ∧ Γ = sheet (Real.tan θ) u ∧
      K = solid (Real.tan θ) u ∧ AffineSupport θ (capSupport θ Γ ν) u := by
  obtain ⟨u,hu,hs,hg,hk,hν⟩ := h.parametrization hθ hn
  have hm : MapsTo (position u) (disk n (Real.tan θ)) Γ := by
    rw [hg]; exact fun _ hx => mem_image_of_mem _ hx
  have hp : Supports (Real.tan θ) Γ (support u) := hg.symm ▸ hu.supports
  exact ⟨u,hu,hs,hg,hk,hp.unique (support_pull h hθ),
    fun _ hx => changeChart_tensor h hθ hu hm hν hx⟩

theorem cap_area_density (h : CapillarySurface θ Γ K ν) (hn : 0 < n) (hθ : Acute θ)
    (hk : k ≤ n) :
    capillaryArea θ k K = ((μHE[n] : Measure (E (n+1))).restrict (unitCap n θ)).withDensity
      (fun q => ENNReal.ofReal
        (weight θ q * roundSigma θ k (capSupport θ Γ ν) q / (n.choose k : ℝ))) := by
  obtain ⟨u,hu,_,hg,_,ha⟩ := affine_of_surface h hn hθ
  have hp : Supports (Real.tan θ) Γ (support u) := hg.symm ▸ hu.supports
  have hs : C2 (Real.tan θ) (support u) := fun _ hx => support_cd2 (hu.reg _ hx)
  rw [capillaryArea_density hn hθ h hk hp hs,← unitCap_acute n hθ]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (unitCap_compact n (of_acute hθ)).measurableSet] with q hq
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  simp only [coordinates_zeta,capWeight_angle hθ,weight,sphericalSigma,lift_support,
    ha.sigma_eq hθ hx (hu.reg _ hx) hk]


end Wide

end CapillaryLp

