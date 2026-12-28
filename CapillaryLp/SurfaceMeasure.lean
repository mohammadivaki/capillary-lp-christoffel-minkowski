import CapillaryLp.LocalSurfaceArea

/-! # Definition 2.7 and the density of the capillary area measure -/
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

variable {j : ℕ} {L : Module.End ℝ (E n)}

open Steiner
open scoped ENNReal

/-- The capillary area measure of the body, written in terms of its
classical area measure. The integral formula below identifies it from the
normal and the principal curvatures of the surface. -/
def capillaryArea (θ : ℝ) (k : ℕ) (K : Solid (n+1)) : Measure (E (n+1)) :=
  (((areaMeasure K k).restrict (normalCap n (Real.tan θ))).map
    (shiftDown (Real.tan θ))).withDensity
      (fun q => ENNReal.ofReal (capWeight (Real.tan θ) q))

theorem capillaryArea_solid (hn : 0 < n) (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (hk : k ≤ n) :
    capillaryArea θ k (solid (Real.tan θ) u) = capillaryMeasure (Real.tan θ) k u :=
  ((solid_patch hn hθ.tan_pos hu).capillary_weight hu hk).symm

theorem CapillarySurface.translated_bijective (h : CapillarySurface θ Γ K ν)
    (hθ : Acute θ) (hn : 0 < n) :
    BijOn (translatedNormal θ ν) Γ (translatedCap n (Real.tan θ)) := by
  obtain ⟨u,hu,_,rfl,_,he⟩ := h.parametrization hθ hn
  exact (capGauss_bijective hu).congr (translatedNormal_eq hθ hu he).symm

theorem capillaryArea_finite (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (hk : k ≤ n) : IsFiniteMeasure (capillaryArea θ k K) := by
  obtain ⟨u,hu,_,_,rfl,_⟩ := h.parametrization hθ hn
  rw [capillaryArea_solid hn hθ hu hk]
  exact capillary_finite hθ.tan_pos hu k

theorem definition_2_7 (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (hk : k ≤ n) (hW : MeasurableSet W) :
    (capillaryArea θ k K).real W = (n.choose k : ℝ)⁻¹ *
      ∫ q in Γ ∩ translatedNormal θ ν ⁻¹' W, surfaceWeight θ Γ ν (n-k) q ∂μHE[n] := by
  obtain ⟨u,hu,_,rfl,rfl,he⟩ := h.parametrization hθ hn
  rw [capillaryArea_solid hn hθ hu hk,capillary_image_integral hθ.tan_pos hu hk hW,
    surfaceWeight_integral hθ hu h he hW (Nat.sub_le n k)]

/-- The elementary symmetric function of the principal radii in the
coordinates of the translated sphere. -/
def sphericalSigma (k : ℕ) (s : E n → ℝ) (x : E n) := sigma k (lift s) x

theorem sphericalSigma_eigen (hs : ContDiffAt ℝ 2 s x) (hk : k ≤ n) :
    sphericalSigma k s x = Matrix.eigenEsymm (raised (gMat x) (tauMat s x))
      (raised_symm _ (tauMat_symm hs)) k := by
  have he := sigma_eigen (show ContDiffAt ℝ 2 (lift s) x from (w_cd2 x).mul hs) hk
  unfold sphericalSigma
  simpa only [support_lift] using he.symm

theorem capillaryArea_density (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (hk : k ≤ n) (hs : Supports (Real.tan θ) Γ s) (hr : C2 (Real.tan θ) s) :
    capillaryArea θ k K =
      ((μHE[n] : Measure (E (n+1))).restrict (translatedCap n (Real.tan θ))).withDensity
        (fun q => ENNReal.ofReal
          (capWeight (Real.tan θ) q * sphericalSigma k s (coordinates (Real.tan θ) q) /
            (n.choose k : ℝ))) := by
  obtain ⟨u,hu,_,rfl,rfl,_⟩ := h.parametrization hθ hn
  rw [capillaryArea_solid hn hθ hu hk,capillary_density hk]
  have hl : EqOn u (lift s) (disk n (Real.tan θ)) := by
    intro x hx
    have hh := congrArg (w x * ·) (hu.supports.unique hs hx)
    exact (congrFun (lift_support u) x).symm.trans hh
  have hL : C2 (Real.tan θ) (lift s) := fun x hx => (w_cd2 x).mul (hr _ hx)
  apply withDensity_congr_ae
  have hm := (zeta_meas n (Real.tan θ)).measurableSet_image'
    (disk_compact n (Real.tan θ)).measurableSet
  filter_upwards [ae_restrict_mem hm] with q hq
  obtain ⟨x,hx,rfl⟩ := hq
  simp only [coordinates_zeta,sphericalSigma,sigma,area,mixedHess,
    disk_Hess_eq hθ.tan_pos hu.reg hL hl hx]


end CapillaryLp

