import CapillaryLp.Belt
import CapillaryLp.LiftMeasure

/-! # The lifted measure of a spherical belt -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}

open Real

variable {a b θ : ℝ} {U : Set L} {D : Set Lᗮ} {I : Set ℝ}

variable [MeasurableSpace V] [BorelSpace V]


theorem bearing_meas (L : Submodule ℝ V) : Measurable (bearing L) :=
  unit_meas.comp L.orthogonalProjectionOnto.continuous.measurable

theorem belt_meas (hu : U ⊆ sphere 0 1) (hd : D ⊆ sphere 0 1) (hi : I ⊆ angles)
    (hu' : MeasurableSet U) (hd' : MeasurableSet D) (hi' : MeasurableSet I) :
    MeasurableSet (belt L U D I) := by
  have he : belt L U D I = sphere (0:V) 1 ∩ (tilt L ⁻¹' I ∩
      (bearing L ⁻¹' U ∩ bearing Lᗮ ⁻¹' D)) := by
    ext x
    rw [mem_belt hu hd hi,mem_inter_iff,mem_sphere_zero_iff_norm]
    rfl
  rw [he]
  exact isClosed_sphere.measurableSet.inter (((tilt_cont L).measurable hi').inter
    ((bearing_meas L hu').inter (bearing_meas _ hd')))

def angleMass (j e : ℕ) (I : Set ℝ) := ∫⁻ β in I, density j e β

omit [MeasurableSpace V] [BorelSpace V] in
theorem belt_at (hu : U ⊆ sphere 0 1) (hd : D ⊆ sphere 0 1) (hi : I ⊆ angles)
    (hi' : MeasurableSet I) (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (j e : ℕ) :
    ∫⁻ β in angles, density j e β *
      (belt L U D I).indicator 1 (blend ξ η β) =
      U.indicator (fun _ => D.indicator (fun _ => angleMass j e I) η) ξ := by
  by_cases hh : ξ ∈ U ∧ η ∈ D
  · rw [indicator_of_mem hh.1,indicator_of_mem hh.2,angleMass]
    conv_rhs => rw [← inter_eq_left.mpr hi,← Measure.restrict_restrict hi',← lintegral_indicator hi']
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro β hβ
    have he := blend_mem_belt hu hd hi hξ hη hβ
    by_cases h : β ∈ I
    · simp [indicator_of_mem (he.mpr ⟨h,hh⟩),h]
    simp [indicator_of_notMem (mt (fun hb => (he.mp hb).1) h),h]
  have hz : U.indicator (fun _ => D.indicator (fun _ => angleMass j e I) η) ξ = 0 := by
    by_cases hx : ξ ∈ U
    · rw [indicator_of_mem hx,indicator_of_notMem (fun hy => hh ⟨hx,hy⟩)]
    exact indicator_of_notMem hx _
  rw [hz]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [ae_restrict_mem (show MeasurableSet angles from measurableSet_Ioo)] with β hβ
  have he := blend_mem_belt hu hd hi hξ hη hβ
  rw [indicator_of_notMem (fun hb => hh (he.mp hb).2),mul_zero]

theorem belt_average (hu : U ⊆ sphere 0 1) (hd : D ⊆ sphere 0 1) (hi : I ⊆ angles)
    (hd' : MeasurableSet D) (hi' : MeasurableSet I) (hξ : ‖ξ‖ = 1) (j e : ℕ) :
    averaged L j e ((belt L U D I).indicator 1) ξ =
      U.indicator (fun _ => angleMass j e I * angular Lᗮ D) ξ := by
  unfold averaged
  rw [lintegral_congr_ae (angular_sphere.mono (fun _ hη => belt_at hu hd hi hi' hξ hη j e))]
  by_cases hx : ξ ∈ U
  · simp only [indicator_of_mem hx]
    rw [lintegral_indicator hd',setLIntegral_const]
  simp [hx]

theorem belt_lifting (hu : U ⊆ sphere 0 1) (hd : D ⊆ sphere 0 1) (hi : I ⊆ angles)
    (hu' : MeasurableSet U) (hd' : MeasurableSet D) (hi' : MeasurableSet I) (j e : ℕ)
    (μ : Measure L) (hμ : ∀ᵐ ξ ∂μ, ‖ξ‖ = 1) :
    lifting L j e μ (belt L U D I) = angleMass j e I * angular Lᗮ D * μ U := by
  rw [lifting_apply _ _ _ _ (belt_meas hu hd hi hu' hd' hi'),
    lintegral_congr_ae (hμ.mono (fun _ hξ => belt_average hu hd hi hd' hi' hξ j e)),
    lintegral_indicator hu',setLIntegral_const]

end CapillaryLp.Steiner
