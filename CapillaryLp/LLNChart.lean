import CapillaryLp.ChangeCapChart
import CapillaryLp.LLNFormula

/-! # The stereographic ball and the capillary conormal -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp.Wide

variable {n : ℕ} {θ : ℝ} {x z : E n}

/-- The affine coordinate of the normal with stereographic coordinate z. -/
def inverseChangeChart (z : E n) : E n := (2 / (1 - ‖z‖^2)) • z

theorem changeChart_eq (x : E n) : changeChart x = (w x + 1)⁻¹ • x := by
  rw [changeChart,project,direction_vertical,direction,ContinuousLinearEquiv.symm_apply_apply]
  change (1 + (w x)⁻¹)⁻¹ • ((w x)⁻¹ • x) = _
  rw [smul_smul]
  congr 1
  have hw := w_pos x
  field_simp

@[simp] theorem changeChart_neg (x : E n) : changeChart (-x) = -changeChart x := by
  simp only [changeChart_eq,w_formula,norm_neg,smul_neg]

@[simp] theorem inverseChangeChart_neg (z : E n) :
    inverseChangeChart (-z) = -inverseChangeChart z := by
  simp [inverseChangeChart]

theorem changeChart_gap (x : E n) : 1 - ‖changeChart x‖^2 = 2 / (w x + 1) := by
  have hw := w_pos x
  rw [changeChart_eq,norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp
  nlinarith [w_sq x]

@[simp] theorem inverseChangeChart_changeChart (x : E n) :
    inverseChangeChart (changeChart x) = x := by
  rw [inverseChangeChart,changeChart_gap,changeChart_eq,smul_smul]
  have hw := w_pos x
  rw [show 2 / (2 / (w x + 1)) * (w x + 1)⁻¹ = 1 by field_simp,one_smul]

theorem changeChart_bijOn (n : ℕ) (hθ : Acute θ) :
    BijOn changeChart (disk n (Real.tan θ)) (disk n (radius θ)) := by
  refine ⟨fun _ hx => changeChart_region hθ hx,
    (Function.LeftInverse.injective inverseChangeChart_changeChart).injOn,fun z hz => ?_⟩
  obtain ⟨x,hx,he⟩ := (mem_normalCap hθ).mpr ((stereo_region (of_acute hθ)).mpr hz)
  exact ⟨x,hx, (stereo_inj n) ((stereo_changeChart _).trans he)⟩

theorem inverseChangeChart_region (hθ : Acute θ) (hz : z ∈ disk n (radius θ)) :
    inverseChangeChart z ∈ disk n (Real.tan θ) := by
  obtain ⟨x,hx,rfl⟩ := (changeChart_bijOn n hθ).surjOn hz
  simpa only [inverseChangeChart_changeChart]

theorem changeChart_inverseChangeChart (hθ : Acute θ) (hz : z ∈ disk n (radius θ)) :
    changeChart (inverseChangeChart z) = z := by
  obtain ⟨x,_,rfl⟩ := (changeChart_bijOn n hθ).surjOn hz
  rw [inverseChangeChart_changeChart]

theorem inverseChangeChart_bijOn (n : ℕ) (hθ : Acute θ) :
    BijOn inverseChangeChart (disk n (radius θ)) (disk n (Real.tan θ)) := by
  refine ⟨fun _ hz => inverseChangeChart_region hθ hz,?_,fun x hx =>
    ⟨_,changeChart_region hθ hx,inverseChangeChart_changeChart _⟩⟩
  intro z hz y hy he
  exact (changeChart_inverseChangeChart hθ hz).symm.trans
    ((congrArg changeChart he).trans (changeChart_inverseChangeChart hθ hy))

theorem inverseChangeChart_smooth (hθ : Acute θ) (hz : z ∈ disk n (radius θ)) :
    ContDiffAt ℝ ∞ inverseChangeChart z := by
  have hs : ContDiff ℝ ∞ (fun z : E n => ‖z‖^2) := by
    simpa only [real_inner_self_eq_norm_sq,id_eq] using
      (show ContDiff ℝ ∞ (fun z : E n => ⟪z,z⟫) from contDiff_id.inner ℝ contDiff_id)
  have hp : 0 < 1 - ‖z‖^2 := by
    obtain ⟨x,_,rfl⟩ := (changeChart_bijOn n hθ).surjOn hz
    rw [changeChart_gap]
    have := w_pos x
    positivity
  exact (contDiffAt_const.div (contDiffAt_const.sub hs.contDiffAt) hp.ne').smul contDiffAt_id

theorem radius_eq_sin_div (hθ : Angle θ) :
    radius θ = Real.sin θ / (1 + Real.cos θ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hc : 0 < 1 + Real.cos θ := by linarith [hθ.lower]
  apply (sq_eq_sq₀ (radius_pos hθ).le (by positivity)).mp
  rw [radius_sq hθ]
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem changeChart_rim (hθ : Acute θ) (hx : ‖x‖ = Real.tan θ) :
    ‖changeChart x‖ = radius θ := by
  have hw : (w x)⁻¹ = Real.cos θ := contact_angle hθ.cos_pos hx
  have hp := w_pos x
  rw [changeChart_eq,norm_smul,Real.norm_of_nonneg (by positivity),hx,radius_eq_sin_div (of_acute hθ),
    Real.tan_eq_sin_div_cos,← hw]
  field_simp

theorem inverseChangeChart_rim (hθ : Acute θ) (hz : ‖z‖ = radius θ) :
    ‖inverseChangeChart z‖ = Real.tan θ := by
  have hc := hθ.cos_pos
  have he : 1 - ‖z‖^2 = 2 * Real.cos θ / (1 + Real.cos θ) := by
    rw [hz,radius_sq (of_acute hθ)]
    field_simp
    ring
  rw [inverseChangeChart,he,norm_smul,Real.norm_of_nonneg (by positivity),hz,
    radius_eq_sin_div (of_acute hθ),Real.tan_eq_sin_div_cos]
  field_simp

end CapillaryLp.Wide
