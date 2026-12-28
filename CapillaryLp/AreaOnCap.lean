import CapillaryLp.ChangeSigma
import CapillaryLp.SurfaceBoundaryMeasure

/-! # The capillary area measure as an integral on the cap -/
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


theorem integrable_on_cap (hθ : Angle θ) (hf : ContinuousOn Φ (unitCap n θ)) :
    IntegrableOn Φ (unitCap n θ) μHE[n] := by
  let : IsFiniteMeasure ((μHE[n] : Measure (E (n+1))).restrict (unitCap n θ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact unitCap_finite _ _⟩
  have hh := hf.integrableOn_compact
    (μ:=(μHE[n] : Measure (E (n+1))).restrict (unitCap n θ)) (unitCap_compact _ hθ)
  rwa [IntegrableOn,Measure.restrict_restrict (unitCap_compact _ hθ).measurableSet,
    inter_self] at hh

theorem IsCapSupport.roundSigma_cont (hσ : IsCapSupport θ σ) (hθ : Angle θ) (k : ℕ) :
    ContinuousOn (roundSigma θ k σ) (unitCap n θ) :=
  (continuousOn_const.mul (md_cont (hσ.radii hθ).1 (metricMatrix_cont n hθ) k)).div
    (continuous_id.matrix_det.comp_continuousOn (metricMatrix_cont n hθ))
    (fun q _ => (metricMatrix_pos θ q).det_pos.ne')

theorem IsCapSupport.roundSigma_pos (hσ : IsCapSupport θ σ) (hθ : Angle θ)
    (hk : k ≤ n) (hq : q ∈ unitCap n θ) : 0 < roundSigma θ k σ q := by
  have hh : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  exact div_pos (mul_pos hh (md_pos ((hσ.radii hθ).2 _ hq) (metricMatrix_pos θ q) _))
    (metricMatrix_pos θ q).det_pos

theorem weight_cont (n : ℕ) (θ : ℝ) : Continuous (weight (n:=n) θ) := by
  unfold weight
  fun_prop

theorem definition_2_7 (h : CapillarySurface θ Γ K ν) (hn : 0 < n) (hθ : Acute θ)
    (hk : k ≤ n) (hW : MeasurableSet W) (hw : W ⊆ unitCap n θ) :
    (capillaryArea θ k K).real W = (n.choose k : ℝ)⁻¹ *
      ∫ q in W, weight θ q * roundSigma θ k (capSupport θ Γ ν) q ∂μHE[n] := by
  have ha := of_acute hθ
  have hs : IsCapSupport θ (capSupport θ Γ ν) := ⟨Γ,K,ν,h,fun _ _ => rfl⟩
  let f := fun q => weight θ q * roundSigma θ k (capSupport θ Γ ν) q / (n.choose k : ℝ)
  have hc : ContinuousOn f (unitCap n θ) :=
    ((weight_cont n θ).continuousOn.mul (hs.roundSigma_cont ha k)).div_const _
  have hp (q) (hq : q ∈ unitCap n θ) : 0 ≤ f q :=
    div_nonneg (mul_nonneg (weight_positive ha hq).le (hs.roundSigma_pos ha hk hq).le)
      (by positivity)
  have hi := (integrable_on_cap ha hc).mono_set hw
  have hnn : 0 ≤ᵐ[(μHE[n] : Measure (E (n+1))).restrict W] f :=
    (ae_restrict_mem hW).mono fun _ hq => hp _ (hw hq)
  rw [Measure.real,cap_area_density h hn hθ hk,withDensity_apply _ hW,
    Measure.restrict_restrict hW,inter_eq_self_of_subset_left hw,
    ← ofReal_integral_eq_lintegral_ofReal hi hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]
  unfold f
  simp only [div_eq_inv_mul,integral_const_mul]

theorem cap_rim (n : ℕ) (hθ : Acute θ) :
    unitCap n θ ∩ ground n = zeta (Real.tan θ) '' sphere 0 (Real.tan θ) := by
  ext q
  constructor
  · rintro ⟨hq,hg⟩
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    exact ⟨x,mem_sphere_zero_iff_norm.mpr ((zeta_ground hθ).mp hg),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(zeta_bijective n hθ).mapsTo (sphere_subset_closedBall hx),
      (zeta_ground hθ).mpr (mem_sphere_zero_iff_norm.mp hx)⟩

theorem rim_zero (h : CapillarySurface θ Γ K ν) (hn : 0 < n) (hθ : Acute θ)
    (hk : k ≤ n) (hw : W ⊆ unitCap n θ ∩ ground n) : capillaryArea θ k K W = 0 := by
  rw [cap_rim n hθ] at hw
  exact measure_mono_null hw (remark_2_8_surface hn hθ h hk).2.1


end Wide

end CapillaryLp

