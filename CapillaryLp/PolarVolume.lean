import CapillaryLp.Distance
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-! # Euclidean surface measure and the radial integral -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable [MeasurableSpace V] [BorelSpace V]


abbrev Ray := Ioi (0 : ℝ)

/-- The integral of t^l from zero to r for nonnegative r. -/
def coeff (l : ℕ) (r : ℝ) := ENNReal.ofReal (r^(l+1)/(l+1:ℝ))

theorem coeff_pos (hr : 0 < r) (l : ℕ) : 0 < coeff l r :=
  ENNReal.ofReal_pos.mpr (by positivity)

@[simp] theorem coeff_ne_top (l : ℕ) (r : ℝ) : coeff l r ≠ ∞ := ENNReal.ofReal_ne_top

theorem coeff_real (hr : 0 ≤ r) (l : ℕ) :
    (coeff l r).toReal = r^(l+1)/(l+1:ℝ) := ENNReal.toReal_ofReal (by positivity)

def angular (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] : Measure V :=
  (volume : Measure V).toSphere.map Subtype.val

instance : IsFiniteMeasure (angular V) := by unfold angular; infer_instance

omit [FiniteDimensional ℝ V] in
theorem unit_meas : Measurable (unit : V → V) :=
  measurable_id.norm.inv.smul measurable_id

theorem angular_apply (hW : MeasurableSet W) :
    angular V W = (volume : Measure V).toSphere (Subtype.val ⁻¹' W) :=
  Measure.map_apply measurable_subtypeVal hW

theorem angular_sphere : ∀ᵐ u ∂angular V, ‖u‖ = 1 := by
  rw [ae_iff]
  change angular V {u | ‖u‖ = 1}ᶜ = 0
  rw [angular_apply (measurableSet_eq_fun continuous_norm.measurable measurable_const).compl]
  convert measure_empty (μ:=(volume : Measure V).toSphere) using 2
  ext u
  simp

theorem lintegral_radial {f : V → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ v in ({0}ᶜ : Set V), f v = ∫⁻ u, ∫⁻ t : Ray,
      f ((t:ℝ) • u) ∂Measure.volumeIoiPow (finrank ℝ V - 1) ∂angular V := by
  have he := (volume : Measure V).measurePreserving_homeomorphUnitSphereProd
  rw [← lintegral_subtype_comap (measurableSet_singleton _).compl f]
  have hm : Measurable (fun z : V × Ray => f ((z.2:ℝ) • z.1)) :=
    hf.comp ((measurable_subtypeVal.comp measurable_snd).smul measurable_fst)
  rw [angular,lintegral_map hm.lintegral_prod_right measurable_subtypeVal]
  have hm' : Measurable (fun z : sphere (0:V) 1 × Ray => f ((z.2:ℝ) • (z.1:V))) :=
    hf.comp ((measurable_subtypeVal.comp measurable_snd).smul
      (measurable_subtypeVal.comp measurable_fst))
  rw [← lintegral_prod _ hm'.aemeasurable,← he.lintegral_comp hm']
  apply lintegral_congr
  intro v
  have hh := (congrArg Subtype.val ((homeomorphUnitSphereProd V).symm_apply_apply v)).symm
  rw [homeomorphUnitSphereProd_symm_apply_coe] at hh
  exact congrArg f hh

end CapillaryLp.Steiner
