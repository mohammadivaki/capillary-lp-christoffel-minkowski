import CapillaryLp.PrincipalCurvatures

/-! # The surface integral of the elementary symmetric functions of curvature -/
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

def surfaceWeight (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (j : ℕ)
    (q : E (n+1)) :=
  (1 - Real.cos θ * ⟪ν q,vertical n⟫) * (principalCurvatures Γ ν q).esymm j

def surfaceLayer (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1))
    (W : Set (E (n+1))) (r : ℝ) :=
  {z ∈ upperHalf n | ∃ q ∈ Γ, ∃ t ∈ Ioo (0:ℝ) r,
    z = capillaryOffset θ ν t q ∧ translatedNormal θ ν q ∈ W}

theorem translatedNormal_eq (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (he : ∀ x ∈ disk n (Real.tan θ), ν (position u x) = direction x) :
    EqOn (translatedNormal θ ν) (capGauss (Real.tan θ) u) (sheet (Real.tan θ) u) := by
  rintro _ ⟨x,hx,rfl⟩
  rw [translatedNormal,he _ hx,capGauss_position hu hx,zeta,shiftDown,pole_angle n hθ]

theorem surfaceLayer_eq (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (he : ∀ x ∈ disk n (Real.tan θ), ν (position u x) = direction x)
    (W : Set (E (n+1))) (r : ℝ) :
    surfaceLayer θ (sheet (Real.tan θ) u) ν W r = capLayer (Real.tan θ) u W r := by
  ext z
  refine and_congr_right (fun _ => exists_congr fun q => and_congr_right fun hq =>
    exists_congr fun t => and_congr_right fun _ => ?_)
  rw [capillaryOffset,translatedNormal_eq hθ hu he hq]

theorem surfaceWeight_eq (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (h : CapillarySurface θ (sheet (Real.tan θ) u) K ν)
    (he : ∀ x ∈ disk n (Real.tan θ), ν (position u x) = direction x) (hj : j ≤ n) :
    EqOn (surfaceWeight θ (sheet (Real.tan θ) u) ν j)
      (curvatureWeight (Real.tan θ) u j) (sheet (Real.tan θ) u) := by
  have hm : MapsTo (position u) (disk n (Real.tan θ)) (sheet (Real.tan θ) u) :=
    fun _ hy => mem_image_of_mem _ hy
  rintro _ ⟨x,hx,rfl⟩
  rw [surfaceWeight,principal_esymm hu hθ.tan_pos hx (h.charts _ (hm hx)) hm he hj,he _ hx,
    curvatureWeight,outerNormal,normalIndex_position hu hx,pole_angle n hθ,
    real_inner_smul_left,real_inner_comm (direction x)]

theorem surfaceWeight_integral (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (h : CapillarySurface θ (sheet (Real.tan θ) u) K ν)
    (he : ∀ x ∈ disk n (Real.tan θ), ν (position u x) = direction x)
    (hW : MeasurableSet W) (hj : j ≤ n) :
    (∫ q in sheet (Real.tan θ) u ∩ translatedNormal θ ν ⁻¹' W,
        surfaceWeight θ (sheet (Real.tan θ) u) ν j q ∂μHE[n]) =
      ∫ q in sheet (Real.tan θ) u ∩ capGauss (Real.tan θ) u ⁻¹' W,
        curvatureWeight (Real.tan θ) u j q ∂μHE[n] := by
  have hw : sheet (Real.tan θ) u ∩ translatedNormal θ ν ⁻¹' W =
      sheet (Real.tan θ) u ∩ capGauss (Real.tan θ) u ⁻¹' W := by
    ext q
    exact and_congr_right fun hq => by
      rw [mem_preimage,mem_preimage,translatedNormal_eq hθ hu he hq]
  have hm := ((zeta_meas n (Real.tan θ)).measurable hW).inter
    (disk_compact n (Real.tan θ)).measurableSet
  rw [hw,sheet_over hu,hu.area_integral inter_subset_right hm,hu.area_integral inter_subset_right hm]
  exact setIntegral_congr_fun hm fun x hx =>
    congrArg (_ * ·) (surfaceWeight_eq hθ hu h he hj (mem_image_of_mem _ hx.2))

theorem lemma_2_6_surface (hn : 0 < n) (hθ : Acute θ) (h : CapillarySurface θ Γ K ν)
    (hW : MeasurableSet W) (hr : 0 < r) :
    volume.real (surfaceLayer θ Γ ν W r) =
      ∑ j ∈ Finset.range (n+1), r^(n+1-j) / (n+1-j:ℝ) *
        ∫ q in Γ ∩ translatedNormal θ ν ⁻¹' W, surfaceWeight θ Γ ν (n-j) q ∂μHE[n] := by
  obtain ⟨u,hu,_,rfl,_,he⟩ := h.parametrization hθ hn
  rw [surfaceLayer_eq hθ hu he,lemma_2_6 hn hθ.tan_pos hu hW hr]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [surfaceWeight_integral hθ hu h he hW (Nat.sub_le n j)]


end CapillaryLp

