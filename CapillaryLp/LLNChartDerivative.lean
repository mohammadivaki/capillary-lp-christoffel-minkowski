import CapillaryLp.LLNChart

/-! # The capillary conormal in stereographic coordinates -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp.Wide

variable {n : ℕ} {θ : ℝ} {x z : E n}

theorem changeChart_radial (x : E n) :
    fderiv ℝ changeChart x x = (w x)⁻¹ • changeChart x := by
  have hw := w_pos x
  have hp : 0 < w x + 1 := by positivity
  have he : (fun y : E n => w y + 1) • (changeChart (n:=n)) = id := by
    funext y
    change (w y + 1) • changeChart y = id y
    have := w_pos y
    rw [changeChart_eq,smul_inv_smul₀ (by positivity : w y + 1 ≠ 0),id_eq]
  have hd := (((w_diff x).hasFDerivAt.add_const 1).smul
    ((changeChart_smooth x).differentiableAt (by simp)).hasFDerivAt)
  rw [he] at hd
  have ha : (w x + 1) • fderiv ℝ changeChart x x +
      fderiv ℝ w x x • changeChart x = x :=
    DFunLike.congr_fun (hd.unique (hasFDerivAt_id x)) x
  apply smul_right_injective (E n) hp.ne'
  dsimp only
  rw [eq_sub_of_add_eq ha,D_w,real_inner_self_eq_norm_sq,changeChart_eq,smul_smul,smul_smul,
    smul_smul,← one_smul ℝ x,smul_smul,smul_smul,← sub_smul]
  congr 1
  simp only [one_smul,mul_one]
  field_simp
  nlinarith [w_sq x]

/-- The oblique field in the stereographic coordinates of Section 6. -/
def stereoOblique (θ : ℝ) (z : E n) : E n := (Real.sin θ)⁻¹ • z

@[simp] theorem stereoOblique_neg (θ : ℝ) (z : E n) :
    stereoOblique θ (-z) = -stereoOblique θ z := smul_neg _ _

theorem stereoOblique_smooth (n : ℕ) (θ : ℝ) :
    ContDiff ℝ ∞ (stereoOblique (n:=n) θ) := contDiff_id.const_smul _

theorem changeChart_mu (hθ : Acute θ) (hx : ‖x‖ = Real.tan θ) :
    fderiv ℝ changeChart x (mu (Real.tan θ) x) = stereoOblique θ (changeChart x) := by
  have hw : (w x)⁻¹ = Real.cos θ := contact_angle hθ.cos_pos hx
  have hp := w_pos x
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 (of_acute hθ).2
  rw [mu,map_smul,changeChart_radial,smul_smul,stereoOblique,Real.tan_eq_sin_div_cos,← hw]
  congr 1
  field_simp

theorem stereoOblique_inner (hθ : Angle θ) (hz : ‖z‖ = radius θ) :
    ⟪stereoOblique θ z,DiskSpace.LLN.outward (radius θ) z⟫ = 1 / (1 + Real.cos θ) := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hr := radius_pos hθ
  rw [stereoOblique,DiskSpace.LLN.outward,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hz,show (radius θ)⁻¹ * radius θ ^ 2 = radius θ by field_simp,
    radius_eq_sin_div hθ]
  field_simp

theorem inverseChangeChart_D (hθ : Acute θ) (hx : x ∈ disk n (Real.tan θ)) (a : E n) :
    fderiv ℝ inverseChangeChart (changeChart x) (fderiv ℝ changeChart x a) = a := by
  have he : inverseChangeChart ∘ (changeChart (n:=n)) = id :=
    funext inverseChangeChart_changeChart
  have hd := ((inverseChangeChart_smooth hθ (changeChart_region hθ hx)).differentiableAt
    (by simp)).hasFDerivAt.comp x ((changeChart_smooth x).differentiableAt (by simp)).hasFDerivAt
  rw [he] at hd
  exact DFunLike.congr_fun (hd.unique (hasFDerivAt_id x)) a

theorem inverseChangeChart_mu (hθ : Acute θ) (hz : ‖z‖ = radius θ) :
    fderiv ℝ inverseChangeChart z (stereoOblique θ z) =
      mu (Real.tan θ) (inverseChangeChart z) := by
  have hh := inverseChangeChart_rim hθ hz
  have he := inverseChangeChart_D hθ (mem_disk.mpr hh.le) (mu (Real.tan θ) (inverseChangeChart z))
  rwa [changeChart_mu hθ hh,changeChart_inverseChangeChart hθ (mem_disk.mpr hz.le)] at he

theorem inverseChangeChart_matrix (hθ : Acute θ) (hx : x ∈ disk n (Real.tan θ)) :
    mat (fderiv ℝ inverseChangeChart (changeChart x)) * changeMatrix x = 1 := by
  rw [Matrix.ext_iff_mulVec]
  intro v
  rw [← Matrix.mulVec_mulVec,changeMatrix,Matrix.one_mulVec]
  have h := mat_mulVec (fderiv ℝ changeChart x) (WithLp.toLp 2 v)
  rw [WithLp.ofLp_toLp] at h
  rw [h,mat_mulVec,inverseChangeChart_D hθ hx,WithLp.ofLp_toLp]

theorem changeChart_D (hθ : Acute θ) (hz : z ∈ disk n (radius θ)) (a : E n) :
    fderiv ℝ changeChart (inverseChangeChart z) (fderiv ℝ inverseChangeChart z a) = a := by
  have hd := (inverseChangeChart_smooth hθ hz).differentiableAt (by simp)
  have hc := (changeChart_smooth (inverseChangeChart z)).differentiableAt (by simp)
  have he : EqOn (changeChart ∘ inverseChangeChart) id (disk n (radius θ)) :=
    fun _ hu => changeChart_inverseChangeChart hθ hu
  have hh := disk_deriv_eq (radius_pos (of_acute hθ)) hz (hc.comp z hd) (differentiableAt_id) he
  rw [fderiv_comp _ hc hd,fderiv_id] at hh
  exact DFunLike.congr_fun hh a

theorem changeChart_matrix (hθ : Acute θ) (hz : z ∈ disk n (radius θ)) :
    changeMatrix (inverseChangeChart z) * mat (fderiv ℝ inverseChangeChart z) = 1 := by
  have he := inverseChangeChart_matrix hθ (inverseChangeChart_region hθ hz)
  rw [changeChart_inverseChangeChart hθ hz] at he
  exact mul_eq_one_comm.mp he

theorem stereoOblique_pos (hθ : Angle θ) (hz : ‖z‖ = radius θ) :
    0 < ⟪stereoOblique θ z,DiskSpace.LLN.outward (radius θ) z⟫ := by
  rw [stereoOblique_inner hθ hz]
  exact one_div_pos.mpr (by linarith [hθ.lower])

theorem changeChart_rim_bijOn (n : ℕ) (hθ : Acute θ) :
    BijOn changeChart (sphere (0 : E n) (Real.tan θ)) (sphere 0 (radius θ)) := by
  simp only [Set.BijOn,Set.MapsTo,Set.SurjOn,mem_sphere,dist_zero_right]
  refine ⟨fun _ hx => changeChart_rim hθ hx,
    (Function.LeftInverse.injective inverseChangeChart_changeChart).injOn,?_⟩
  intro z hz
  rw [mem_sphere,dist_zero_right] at hz
  exact ⟨_,mem_sphere.mpr (by rw [dist_zero_right,inverseChangeChart_rim hθ hz]),
    changeChart_inverseChangeChart hθ (mem_disk.mpr hz.le)⟩

/-- The Robin equation written in the two coordinates on the cap. -/
theorem stereoRobin_iff (hθ : Acute θ) {s : E n → ℝ}
    (hs : ∀ z ∈ disk n (radius θ), DifferentiableAt ℝ s z) :
    (∀ x, ‖x‖ = Real.tan θ →
      fderiv ℝ (s ∘ changeChart) x (mu (Real.tan θ) x) = Real.cot θ * (s ∘ changeChart) x) ↔
    (∀ z, ‖z‖ = radius θ → fderiv ℝ s z (stereoOblique θ z) = Real.cot θ * s z) := by
  have he (x : E n) (hx : ‖x‖ = Real.tan θ) :
      fderiv ℝ (s ∘ changeChart) x (mu (Real.tan θ) x) =
        fderiv ℝ s (changeChart x) (stereoOblique θ (changeChart x)) := by
    rw [fderiv_comp _ (hs _ (changeChart_region hθ (mem_disk.mpr hx.le)))
      ((changeChart_smooth x).differentiableAt (by simp)),ContinuousLinearMap.comp_apply,
      changeChart_mu hθ hx]
  constructor
  · intro h z hz
    have hh := inverseChangeChart_rim hθ hz
    have ha := h _ hh
    rwa [he _ hh,Function.comp_apply,changeChart_inverseChangeChart hθ (mem_disk.mpr hz.le)] at ha
  · intro h x hx
    rw [he x hx]
    exact h _ (changeChart_rim hθ hx)

theorem inverseChangeChart_rim_bijOn (n : ℕ) (hθ : Acute θ) :
    BijOn inverseChangeChart (sphere (0 : E n) (radius θ)) (sphere 0 (Real.tan θ)) := by
  refine ⟨?_,(inverseChangeChart_bijOn n hθ).injOn.mono sphere_subset_closedBall,?_⟩
  · intro z hz
    rw [mem_sphere,dist_zero_right] at hz ⊢
    exact inverseChangeChart_rim hθ hz
  · intro x hx
    exact ⟨_,(changeChart_rim_bijOn n hθ).mapsTo hx,inverseChangeChart_changeChart x⟩

theorem radius_eq_tan_half (hθ : Angle θ) : radius θ = Real.tan (θ / 2) := by
  have hc : 0 < Real.cos (θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hθ.1],by linarith [hθ.2]⟩
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using Real.sin_two_mul (θ / 2)
  have he : 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 := by
    have hh := Real.cos_two_mul (θ / 2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
    linarith
  rw [radius_eq_sin_div hθ,hs,he,Real.tan_eq_sin_div_cos]
  field_simp

def changeChartHomeomorph (n : ℕ) (hθ : Acute θ) :
    disk n (Real.tan θ) ≃ₜ disk n (radius θ) where
  toFun x := ⟨changeChart x,changeChart_region hθ x.property⟩
  invFun z := ⟨inverseChangeChart z,inverseChangeChart_region hθ z.property⟩
  left_inv x := by
    apply Subtype.ext
    exact inverseChangeChart_changeChart (x : E n)
  right_inv z := by
    apply Subtype.ext
    exact changeChart_inverseChangeChart hθ z.property
  continuous_toFun := by
    have hc : ContinuousOn changeChart (disk n (Real.tan θ)) :=
      fun x _ => (changeChart_smooth x).continuousAt.continuousWithinAt
    exact (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  continuous_invFun := by
    have hc : ContinuousOn inverseChangeChart (disk n (radius θ)) :=
      fun _ hz => (inverseChangeChart_smooth hθ hz).continuousAt.continuousWithinAt
    exact (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _

end CapillaryLp.Wide
