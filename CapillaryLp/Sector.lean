import CapillaryLp.PolarVolume

/-! # The volume of a spherical sector -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable [MeasurableSpace V] [BorelSpace V]


def sector (r : ℝ) (W : Set V) := {v | 0 < ‖v‖ ∧ ‖v‖ < r ∧ unit v ∈ W}

omit [FiniteDimensional ℝ V] in
theorem sector_meas (r : ℝ) (hW : MeasurableSet W) : MeasurableSet (sector r W) :=
  (measurableSet_lt (measurable_const (a:=(0:ℝ))) measurable_norm).inter
    ((measurableSet_lt measurable_norm (measurable_const (a:=r))).inter (unit_meas hW))

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem sector_smul (hu : ‖u‖ = 1) (hs : 0 < s) :
    s • u ∈ sector r W ↔ s < r ∧ u ∈ W := by
  change 0 < ‖s • u‖ ∧ ‖s • u‖ < r ∧ unit (s • u) ∈ W ↔ _
  rw [norm_smul,Real.norm_of_nonneg hs.le,hu,mul_one,unit_smul hs hu,and_iff_right hs]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem sector_ray (hr : 0 < r) (hu : ‖u‖ = 1) (W : Set V) (l : ℕ) :
    ∫⁻ t : Ray, (sector r W).indicator 1 ((t:ℝ) • u) ∂Measure.volumeIoiPow l =
      W.indicator (fun _ => coeff l r) u := by
  classical
  by_cases hw : u ∈ W
  · have he : (fun t : Ray => (sector r W).indicator (1 : V → ℝ≥0∞) ((t:ℝ) • u)) =
        (Iio (⟨r,hr⟩ : Ray)).indicator 1 := by
      ext t
      simp only [indicator,sector_smul hu t.2,hw,and_true,Pi.one_apply,mem_Iio]
      rfl
    rw [he,lintegral_indicator measurableSet_Iio,indicator_of_mem hw,Pi.one_def,
      setLIntegral_one,Measure.volumeIoiPow_apply_Iio]
    rfl
  have he (t : Ray) : (t:ℝ) • u ∉ sector r W := by simp [sector_smul hu t.2,hw]
  simp [he,hw]

theorem sector_volume (hr : 0 < r) (hW : MeasurableSet W) :
    volume (sector r W) = coeff (finrank ℝ V - 1) r * angular V W := by
  have hm := sector_meas r hW
  have he : sector r W ⊆ ({0}ᶜ : Set V) :=
    fun v hv => norm_pos_iff.mp hv.1
  have hh : Measurable ((sector r W).indicator (1 : V → ℝ≥0∞)) :=
    measurable_const.indicator hm
  have h := lintegral_radial hh
  rw [Pi.one_def,lintegral_indicator hm,setLIntegral_one,Measure.restrict_apply hm,
    inter_eq_left.mpr he] at h
  refine h.trans ?_
  rw [← setLIntegral_const,← lintegral_indicator hW]
  exact lintegral_congr_ae (angular_sphere.mono (fun _ hu => sector_ray hr hu W _))

end CapillaryLp.Steiner
