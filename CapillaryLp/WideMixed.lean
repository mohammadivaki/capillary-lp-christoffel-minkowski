import CapillaryLp.StereoReconstruction
import CapillaryLp.SphericalVolume

/-! # The mixed volume of capillary supports for all contact angles -/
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


open Matrix

def roundIndex (θ : ℝ) (q : E (n+1)) := project (translate θ q)

def metricMatrix (θ : ℝ) (q : E (n+1)) := firstForm stereo (roundIndex θ q)

def radiiMatrix (θ : ℝ) (σ : E (n+1) → ℝ) (q : E (n+1)) :=
  roundTensor θ σ (roundIndex θ q)

def mixedTerm (θ : ℝ) (U : Fin n → E (n+1) → ℝ) (q : E (n+1)) :=
  mixedDiscriminant (fun i => raised (metricMatrix θ q) (radiiMatrix θ (U i) q))

def roundSigma (θ : ℝ) (k : ℕ) (σ : E (n+1) → ℝ) (q : E (n+1)) :=
  (n.choose k : ℝ) * md k (radiiMatrix θ σ q) (metricMatrix θ q) / (metricMatrix θ q).det

def capillaryVolume (θ : ℝ) (σ : E (n+1) → ℝ) (U : Fin n → E (n+1) → ℝ) :=
  (1 / (n+1:ℝ)) * ∫ q in unitCap n θ, σ q * mixedTerm θ U q ∂μHE[n]

theorem metricMatrix_pos (θ : ℝ) (q : E (n+1)) : (metricMatrix θ q).PosDef :=
  round_metric_pos _

theorem radiiMatrix_pos (hΓ : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (hq : q ∈ unitCap n θ) : (radiiMatrix θ (capSupport θ Γ ν) q).PosDef :=
  roundTensor_pos hΓ hθ (project_on_cap hθ hq).1

theorem radii_weight (hθ : Angle θ) (hq : q ∈ unitCap n θ) :
    radiiMatrix θ (weight θ) q = metricMatrix θ q :=
  roundTensor_weight hθ (project_on_cap hθ hq).1

theorem roundSigma_eigen (hk : k ≤ n) (hs : (radiiMatrix θ σ q).IsHermitian) :
    roundSigma θ k σ q =
      eigenEsymm (raised (metricMatrix θ q) (radiiMatrix θ σ q)) (raised_symm _ hs) k :=
  (raised_esymm (metricMatrix_pos θ q) hs hk).symm

theorem mixedTerm_copies (hθ : Angle θ) (hk : k ≤ n) (hq : q ∈ unitCap n θ)
    (σ : E (n+1) → ℝ) :
    mixedTerm θ (copies n k σ (weight θ)) q = roundSigma θ k σ q / (n.choose k:ℝ) := by
  have he : (fun i => radiiMatrix θ (copies n k σ (weight θ) i) q) =
      copies n k (radiiMatrix θ σ q) (metricMatrix θ q) := by
    funext i
    unfold copies
    split
    · rfl
    · exact radii_weight hθ hq
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [mixedTerm,discriminant_raised (metricMatrix_pos θ q),he,roundSigma,md]
  field_simp

theorem unitCap_compact (n : ℕ) (hθ : Angle θ) : IsCompact (unitCap n θ) := by
  rw [← (model_bijective n hθ).image_eq]
  exact (disk_compact _ _).image (model_smooth n θ).continuous

/-- Definition 2.3. The supports may change sign. -/
theorem definition_2_3 (hθ : Angle θ) (hk : k ≤ n) (Φ σ : E (n+1) → ℝ) :
    capillaryVolume θ Φ (copies n k σ (weight θ)) =
      (1 / (n+1:ℝ)) * ∫ q in unitCap n θ, Φ q * (roundSigma θ k σ q / (n.choose k:ℝ)) ∂μHE[n] := by
  unfold capillaryVolume
  exact congrArg (_ * ·) (setIntegral_congr_fun (unitCap_compact n hθ).measurableSet
    fun q hq => congrArg (Φ q * ·) (mixedTerm_copies hθ hk hq σ))

theorem definition_2_3_support (hθ : Angle θ) (hk : k ≤ n)
    (hΓ : CapillarySurface θ Γ K ν) (Φ : E (n+1) → ℝ) :
    capillaryVolume θ Φ (copies n k (capSupport θ Γ ν) (weight θ)) =
      (1 / (n+1:ℝ)) * ∫ q in unitCap n θ,
        Φ q * (roundSigma θ k (capSupport θ Γ ν) q / (n.choose k:ℝ)) ∂μHE[n] ∧
    ∀ q ∈ unitCap n θ, ∃ h : (radiiMatrix θ (capSupport θ Γ ν) q).PosDef,
      roundSigma θ k (capSupport θ Γ ν) q =
        eigenEsymm (raised (metricMatrix θ q) (radiiMatrix θ (capSupport θ Γ ν) q))
          (raised_symm _ h.isHermitian) k :=
  ⟨definition_2_3 hθ hk _ _,fun _ hq =>
    ⟨radiiMatrix_pos hΓ hθ hq,roundSigma_eigen hk (radiiMatrix_pos hΓ hθ hq).isHermitian⟩⟩


end Wide

end CapillaryLp

