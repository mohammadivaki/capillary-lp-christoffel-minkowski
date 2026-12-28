import CapillaryLp.LiftMeasure
import CapillaryLp.FacePrism

/-! # The angular integral on a slice perpendicular to the subspace -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}
variable [MeasurableSpace V] [BorelSpace V] {f : V → ℝ≥0∞}

open Real


theorem marginal_rotation [Nontrivial Lᗮ] (hf : Measurable f) (ξ : L) (j : ℕ) :
    ∫⁻ a : Ray, marginal L f ((a:ℝ) • ξ) ∂Measure.volumeIoiPow j =
    ∫⁻ η : Lᗮ, ∫⁻ b : Ray, ∫⁻ a : Ray, f ((a:ℝ) • (ξ:V) + (b:ℝ) • (η:V))
      ∂Measure.volumeIoiPow j ∂Measure.volumeIoiPow (finrank ℝ Lᗮ - 1) ∂angular Lᗮ := by
  let g (a : Ray) (z : Lᗮ) := f ((a:ℝ) • (ξ:V) + (z:V))
  have hg : Measurable (Function.uncurry g) :=
    hf.comp (((measurable_subtypeVal.comp measurable_fst).smul measurable_const).add
      (measurable_subtypeVal.comp measurable_snd))
  change (∫⁻ a : Ray, ∫⁻ z : Lᗮ, g a z ∂volume ∂Measure.volumeIoiPow j) = _
  rw [lintegral_lintegral_swap (f:=g) hg.aemeasurable]
  have hm : Measurable (fun z : Lᗮ => ∫⁻ a : Ray, g a z ∂Measure.volumeIoiPow j) :=
    hg.lintegral_prod_left
  have he := lintegral_radial hm
  rw [restrict_compl_singleton] at he
  exact he

theorem marginal_sector (h : finrank ℝ Lᗮ = e+1) (hr : 0 < r)
    (hW : MeasurableSet W) (hξ : ‖ξ‖ = 1) (j : ℕ) :
    ∫⁻ a : Ray, marginal L ((sector r W).indicator 1) ((a:ℝ) • ξ) ∂Measure.volumeIoiPow j =
      coeff (j+e+1) r * averaged L j e (W.indicator 1) ξ := by
  have hn : Nontrivial Lᗮ := (finrank_pos_iff_of_free ℝ Lᗮ).mp (by omega)
  have hm : Measurable ((sector r W).indicator (1 : V → ℝ≥0∞)) :=
    measurable_const.indicator (sector_meas r hW)
  rw [marginal_rotation hm,h,Nat.add_sub_cancel,averaged,← lintegral_const_mul' _ _ (coeff_ne_top _ _)]
  exact lintegral_congr_ae (angular_sphere.mono (fun _ hη => quadrant_sector hξ hη hr hW _ _))

theorem marginal_zero (L : Submodule ℝ V) (hr : 0 < r) (hW : MeasurableSet W) :
    marginal L ((sector r W).indicator 1) 0 =
      coeff (finrank ℝ Lᗮ - 1) r * surface Lᗮ W := by
  rw [surface_apply _ hW,← sector_volume hr (measurable_subtypeVal hW),← setLIntegral_one,
    ← lintegral_indicator (sector_meas r (measurable_subtypeVal hW))]
  apply lintegral_congr
  intro z
  rw [Submodule.coe_zero,zero_add]
  by_cases hz : (z:V) ∈ sector r W
  · rw [indicator_of_mem hz,indicator_of_mem (sector_submodule.mpr hz)]
    rfl
  rw [indicator_of_notMem hz,indicator_of_notMem (mt sector_submodule.mp hz)]

theorem marginal_sum (H : ConvexBody L) (h : finrank ℝ Lᗮ = e+1) (hr : 0 < r)
    (hW : MeasurableSet W) (hj : j < finrank ℝ L) :
    ∫⁻ ξ, ∫⁻ a : Ray, marginal L ((sector r W).indicator 1) ((a:ℝ) • ξ)
      ∂Measure.volumeIoiPow j ∂term H j =
      coeff (j+e+1) r * lifting L j e (term H j) W := by
  rw [lifting_apply _ _ _ _ hW,← lintegral_const_mul' _ _ (coeff_ne_top _ _)]
  exact lintegral_congr_ae (((expansion H).unit_ae hj).mono
    fun _ hξ => marginal_sector h hr hW hξ _)

end CapillaryLp.Steiner
