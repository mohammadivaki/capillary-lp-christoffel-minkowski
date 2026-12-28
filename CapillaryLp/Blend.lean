import CapillaryLp.PairIntegral
import CapillaryLp.Sector

/-! # Spherical coordinates adapted to an orthogonal decomposition -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}

open Real

def blend (ξ : L) (η : Lᗮ) (β : ℝ) : V := sin β • (ξ:V) + cos β • (η:V)

theorem blend_norm (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (β : ℝ) :
    ‖blend ξ η β‖ = 1 := by
  have he : ⟪(ξ:V),(η:V)⟫ = 0 := (L.mem_orthogonal _).mp η.2 _ ξ.2
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [blend,norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,he,
    norm_smul,norm_smul,show ‖(ξ:V)‖ = 1 from hξ,show ‖(η:V)‖ = 1 from hη,
    mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  linarith only [sin_sq_add_cos_sq β]

theorem blend_radial (ξ : L) (η : Lᗮ) (s β : ℝ) :
    (s * sin β) • (ξ:V) + (s * cos β) • (η:V) = s • blend ξ η β := by
  rw [blend,smul_add,smul_smul,smul_smul]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem blend_meas (L : Submodule ℝ V) :
    Measurable (fun z : L × Lᗮ × ℝ => blend z.1 z.2.1 z.2.2) := by
  unfold blend
  fun_prop

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem blend_ray (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    (hr : 0 < r) (W : Set V) (β : ℝ) (l : ℕ) :
    ∫⁻ t : Ray, (sector r W).indicator 1
        (((t:ℝ) * sin β) • (ξ:V) + ((t:ℝ) * cos β) • (η:V)) ∂Measure.volumeIoiPow l =
      coeff l r * W.indicator 1 (blend ξ η β) := by
  simp_rw [blend_radial]
  rw [sector_ray hr (blend_norm hξ hη β)]
  by_cases h : blend ξ η β ∈ W <;> simp [h]

theorem quadrant_sector (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    (hr : 0 < r) (hW : MeasurableSet W) (j e : ℕ) :
    ∫⁻ b : Ray, ∫⁻ a : Ray, (sector r W).indicator 1
        ((a:ℝ) • (ξ:V) + (b:ℝ) • (η:V)) ∂Measure.volumeIoiPow j ∂Measure.volumeIoiPow e =
      coeff (j+e+1) r * ∫⁻ β in angles, density j e β *
        W.indicator 1 (blend ξ η β) := by
  have hm : Measurable (fun p : ℝ × ℝ => (sector r W).indicator (1:V → ℝ≥0∞)
      (p.2 • (ξ:V) + p.1 • (η:V))) :=
    (measurable_const.indicator (sector_meas r hW)).comp
      ((measurable_snd.smul measurable_const).add (measurable_fst.smul measurable_const))
  rw [pair_integral hm,← lintegral_const_mul' (coeff _ _) _ (coeff_ne_top _ _)]
  apply lintegral_congr
  intro β
  simp only [blend_ray hξ hη hr W,mul_left_comm]

end CapillaryLp.Steiner
