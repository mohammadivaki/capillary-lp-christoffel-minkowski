import CapillaryLp.RadialMeasure

/-! # Integration of functions of the displacement from the nearest point -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable [MeasurableSpace V] [BorelSpace V]


theorem gap_integral_outside (K : ConvexBody V) {f : V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in (K : Set V)ᶜ, f (gap K x) =
    ∑ l ∈ Finset.range (finrank ℝ V), ∫⁻ u, ∫⁻ t : Ray,
      f ((t:ℝ) • u) ∂Measure.volumeIoiPow l ∂term K l := by
  let g (z : V × Ray) := f ((z.2:ℝ) • z.1)
  have hg : Measurable g := hf.comp
    ((measurable_subtypeVal.comp measurable_snd).smul measurable_fst)
  have hh : ∫⁻ x in (K : Set V)ᶜ, f (gap K x) = ∫⁻ z, g z ∂distribution K := by
    rw [distribution,lintegral_map hg (radialPair_meas K)]
    refine setLIntegral_congr_fun K.isClosed.measurableSet.compl ?_
    intro x hx
    change f (gap K x) = f ((radius (gap K x) : ℝ) • unit (gap K x))
    rw [radius_val (gap_pos.mpr hx),norm_smul_unit]
  rw [hh,distribution_eq,lintegral_finsetSum_measure]
  exact Finset.sum_congr rfl fun _ _ => lintegral_prod _ hg.aemeasurable

theorem gap_integral (K : ConvexBody V) {f : V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f (gap K x) = volume (K : Set V) * f 0 +
      ∑ l ∈ Finset.range (finrank ℝ V), ∫⁻ u, ∫⁻ t : Ray,
        f ((t:ℝ) • u) ∂Measure.volumeIoiPow l ∂term K l := by
  rw [← lintegral_add_compl _ K.isClosed.measurableSet,gap_integral_outside K hf]
  congr 1
  rw [mul_comm,← setLIntegral_const]
  exact setLIntegral_congr_fun K.isClosed.measurableSet fun _ hx => congrArg f (gap_eq_zero.mpr hx)

end CapillaryLp.Steiner
