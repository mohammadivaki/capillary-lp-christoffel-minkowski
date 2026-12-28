import CapillaryLp.AngleRange

/-! # Stereographic coordinates for the normal directions -/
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

def scale (x : E n) := 2 / (1 + ‖x‖^2)

def stereo (x : E n) := ambient n (scale x • x,scale x - 1)

def project (d : E (n+1)) := (1 + ⟪d,vertical n⟫)⁻¹ • ((ambient n).symm d).1

def radius (θ : ℝ) := Real.sqrt ((1 - Real.cos θ) / (1 + Real.cos θ))

theorem radius_pos (hθ : Angle θ) : 0 < radius θ :=
  Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hθ.upper) (by linarith [hθ.lower]))

theorem radius_sq (hθ : Angle θ) :
    radius θ ^ 2 = (1 - Real.cos θ) / (1 + Real.cos θ) :=
  Real.sq_sqrt (div_pos (sub_pos.mpr hθ.upper) (by linarith [hθ.lower])).le

theorem scale_pos (x : E n) : 0 < scale x := by unfold scale; positivity

theorem scale_smooth (n : ℕ) : ContDiff ℝ ∞ (scale (n:=n)) := by
  unfold scale
  exact contDiff_const.div (contDiff_const.add (show ContDiff ℝ ∞ (fun x : E n => ‖x‖^2) by
    simpa only [real_inner_self_eq_norm_sq,id_eq] using
      (show ContDiff ℝ ∞ (fun x : E n => ⟪x,x⟫) from contDiff_id.inner ℝ contDiff_id)))
    (fun x => by change 1 + ‖x‖^2 ≠ 0; positivity)

theorem stereo_smooth (n : ℕ) : ContDiff ℝ ∞ (stereo (n:=n)) :=
  (ambient n).contDiff.comp (((scale_smooth n).smul contDiff_id).prodMk
    ((scale_smooth n).sub contDiff_const))

theorem stereo_height (x : E n) : ⟪stereo x,vertical n⟫ = scale x - 1 :=
  vertical_component _

theorem stereo_unit (x : E n) : ‖stereo x‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [stereo,ambient_norm_sq]
  dsimp only
  rw [norm_smul,Real.norm_of_nonneg (scale_pos x).le,scale]
  have hp : (0:ℝ) < 1+‖x‖^2 := by positivity
  field_simp
  ring

theorem project_stereo (x : E n) : project (stereo x) = x := by
  rw [project,stereo_height,add_sub_cancel,stereo,ContinuousLinearEquiv.symm_apply_apply]
  exact inv_smul_smul₀ (scale_pos x).ne' _

theorem stereo_inj (n : ℕ) : Function.Injective (stereo (n:=n)) :=
  Function.LeftInverse.injective project_stereo

theorem project_norm (hd : ‖d‖ = 1) (hh : -1 < ⟪d,vertical n⟫) :
    ‖project d‖^2 = (1 - ⟪d,vertical n⟫) / (1 + ⟪d,vertical n⟫) := by
  obtain ⟨⟨a,t⟩,rfl⟩ := (ambient n).surjective d
  rw [vertical_component] at hh
  change -1 < t at hh
  have he : ‖a‖^2 + t^2 = 1 := by simpa only [hd,one_pow] using (ambient_norm_sq (a,t)).symm
  rw [project,vertical_component,ContinuousLinearEquiv.symm_apply_apply]
  dsimp only
  have hp : 0 < 1+t := by linarith
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  field_simp
  nlinarith

theorem stereo_project (hd : ‖d‖ = 1) (hh : -1 < ⟪d,vertical n⟫) :
    stereo (project d) = d := by
  have hp : 0 < 1+⟪d,vertical n⟫ := by linarith
  have he : scale (project d) = 1+⟪d,vertical n⟫ := by
    rw [scale,project_norm hd hh]
    have hn : 0 < 1 + (1 - ⟪d,vertical n⟫) / (1 + ⟪d,vertical n⟫) := by
      rw [← project_norm hd hh]
      positivity
    field_simp
    ring
  rw [stereo,he,project,smul_inv_smul₀ hp.ne',add_sub_cancel_left]
  obtain ⟨z,rfl⟩ := (ambient n).surjective d
  rw [vertical_component,ContinuousLinearEquiv.symm_apply_apply]

theorem stereo_region (hθ : Angle θ) :
    stereo x ∈ directions n θ ↔ x ∈ disk n (radius θ) := by
  have hp : 0 < 1+Real.cos θ := by linarith [hθ.lower]
  have hw : 0 < 1+‖x‖^2 := by positivity
  change ‖stereo x‖ = 1 ∧ Real.cos θ ≤ ⟪stereo x,vertical n⟫ ↔ _
  rw [and_iff_right (stereo_unit x),stereo_height,scale,le_sub_iff_add_le,le_div_iff₀ hw,
    mem_disk,← sq_le_sq₀ (norm_nonneg _) (radius_pos hθ).le,radius_sq hθ,le_div_iff₀ hp]
  constructor <;> intro ha <;> linarith

theorem stereo_bijective (n : ℕ) (hθ : Angle θ) :
    BijOn stereo (disk n (radius θ)) (directions n θ) := by
  refine ⟨fun _ hx => (stereo_region hθ).mpr hx,(stereo_inj n).injOn,fun d hd => ?_⟩
  have he := stereo_project hd.1 (hθ.lower.trans_le hd.2)
  exact ⟨_,(stereo_region hθ).mp (he.symm ▸ hd),he⟩


end Wide

end CapillaryLp

