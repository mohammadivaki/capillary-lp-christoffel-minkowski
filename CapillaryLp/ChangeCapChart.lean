import CapillaryLp.WideIntegrability
import CapillaryLp.GaussResult
import CapillaryLp.Covariance

/-! # The change from affine to stereographic coordinates on an acute cap -/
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

def changeChart (x : E n) := project (direction x)
def changeMatrix (x : E n) := mat (fderiv ℝ changeChart x)

theorem stereo_changeChart (x : E n) : stereo (changeChart x) = direction x := by
  apply stereo_project (direction_unit x)
  rw [direction_vertical]
  exact (by norm_num : (-1:ℝ) < 0).trans (inv_pos.mpr (w_pos x))

theorem changeChart_smooth (x : E n) : ContDiffAt ℝ ∞ changeChart x := by
  have hh := project_smooth (changeChart x)
  rw [stereo_changeChart] at hh
  exact hh.comp _ (direction_smooth n).contDiffAt

theorem changeChart_normal (x b : E n) :
    fderiv ℝ stereo (changeChart x) (fderiv ℝ changeChart x b) =
      fderiv ℝ direction x b := by
  have he : stereo ∘ (changeChart (n:=n)) = direction := funext stereo_changeChart
  have hd := ((stereo_smooth n).differentiable (by simp) _).hasFDerivAt.comp x
    ((changeChart_smooth x).differentiableAt (by simp)).hasFDerivAt
  rw [he] at hd
  exact (DFunLike.congr_fun hd.fderiv b).symm

theorem changeChart_region (hθ : Acute θ) (hx : x ∈ disk n (Real.tan θ)) :
    changeChart x ∈ disk n (radius θ) := by
  rw [← stereo_region (of_acute hθ),stereo_changeChart]
  exact (mem_normalCap hθ).mp (mem_image_of_mem _ hx)

theorem changeChart_model (hθ : Acute θ) (x : E n) :
    roundIndex θ (zeta (Real.tan θ) x) = changeChart x := by
  rw [roundIndex,zeta_rhs hθ,changeChart]

theorem changeChart_metric (hθ : Acute θ) (x : E n) :
    gMat x = (changeMatrix x)ᵀ * metricMatrix θ (zeta (Real.tan θ) x) * changeMatrix x := by
  ext i j
  rw [changeMatrix,mat_congr_entry,metricMatrix,changeChart_model hθ,firstForm,pairMatrix_form,
    changeChart_normal,changeChart_normal,D_direction,D_direction,ambient_inner]
  rfl

theorem changeMatrix_det (hθ : Acute θ) (x : E n) : (changeMatrix x).det ≠ 0 := by
  have he := (gMat_pos x).det_pos.ne'
  rw [changeChart_metric hθ,det_mul,det_mul,det_transpose] at he
  exact right_ne_zero_of_mul he

theorem changeChart_position (h : NormalPatch (radius θ) Γ ν Y stereo)
    (hΓ : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hm : MapsTo (position u) (disk n (Real.tan θ)) Γ)
    (he : ∀ x ∈ disk n (Real.tan θ), ν (position u x) = direction x) :
    EqOn (Y ∘ changeChart) (position u) (disk n (Real.tan θ)) := by
  intro x hx
  have hc := changeChart_region hθ hx
  exact hΓ.normal_inj hθ (h.surface.mapsTo hc) (hm hx)
    ((h.normal _ hc).trans ((stereo_changeChart x).trans (he _ hx).symm))

theorem changeChart_tensor (hΓ : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hu : Cap (Real.tan θ) u) (hm : MapsTo (position u) (disk n (Real.tan θ)) Γ)
    (he : ∀ x ∈ disk n (Real.tan θ), ν (position u x) = direction x)
    (hx : x ∈ disk n (Real.tan θ)) :
    tauMat (support u) x = (changeMatrix x)ᵀ *
      radiiMatrix θ (capSupport θ Γ ν) (zeta (Real.tan θ) x) * changeMatrix x := by
  obtain ⟨Y,h⟩ := parametrization hΓ (of_acute hθ)
  have hc := (changeChart_smooth x).differentiableAt (by simp)
  have hd := disk_deriv_eq hθ.tan_pos hx ((h.diffY _).comp x hc) (position_diff (hu.reg _ hx))
    (changeChart_position h hΓ hθ hm he)
  rw [fderiv_comp _ (h.diffY _) hc] at hd
  ext i j
  rw [changeMatrix,mat_congr_entry,radiiMatrix,changeChart_model hθ,
    roundTensor_eq h hΓ (of_acute hθ) (changeChart_region hθ hx),secondForm,pairMatrix_form,
    changeChart_normal,← ContinuousLinearMap.comp_apply,hd,second_ambient (hu.reg _ hx),
    tauMat,Matrix.of_apply,tau_support (hu.reg _ hx)]


end Wide

end CapillaryLp

