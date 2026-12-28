import CapillaryLp.SubspaceBody
import CapillaryLp.Blend

/-! # Lifting a measure on the sphere of a subspace -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}
variable [MeasurableSpace V] [BorelSpace V] {f : V → ℝ≥0∞}

open Real


theorem density_meas (j e : ℕ) : Measurable (density j e) := by
  unfold density
  fun_prop

def averaged (L : Submodule ℝ V) (j e : ℕ) (f : V → ℝ≥0∞) (ξ : L) :=
  ∫⁻ η : Lᗮ, ∫⁻ β in angles, density j e β * f (blend ξ η β) ∂volume ∂angular Lᗮ

def lifting (L : Submodule ℝ V) (j e : ℕ) (μ : Measure L) : Measure V :=
  ((μ.prod ((angular Lᗮ).prod (volume.restrict angles))).withDensity
    (fun z => density j e z.2.2)).map (fun z => blend z.1 z.2.1 z.2.2)

theorem lifting_integral (L : Submodule ℝ V) (j e : ℕ) (μ : Measure L)
    (hf : Measurable f) :
    ∫⁻ v, f v ∂lifting L j e μ = ∫⁻ ξ, averaged L j e f ξ ∂μ := by
  let d : L × Lᗮ × ℝ → ℝ≥0∞ := fun z => density j e z.2.2
  have hd : Measurable d := (density_meas _ _).comp (measurable_snd.comp measurable_snd)
  let g : L × Lᗮ × ℝ → ℝ≥0∞ := fun z => f (blend z.1 z.2.1 z.2.2)
  have hg : Measurable g := hf.comp (blend_meas L)
  rw [lifting,lintegral_map hf (blend_meas L),
    lintegral_withDensity_eq_lintegral_mul _ hd hg,lintegral_prod _ (hd.mul hg).aemeasurable]
  apply lintegral_congr
  intro ξ
  exact lintegral_prod _ ((hd.mul hg).comp (measurable_const.prodMk measurable_id)).aemeasurable

theorem lifting_apply (L : Submodule ℝ V) (j e : ℕ) (μ : Measure L)
    (hW : MeasurableSet W) :
    lifting L j e μ W = ∫⁻ ξ, averaged L j e (W.indicator 1) ξ ∂μ := by
  rw [← lifting_integral L j e μ (f:=W.indicator 1) (measurable_const.indicator hW),
    lintegral_indicator hW,Pi.one_def,setLIntegral_one]

end CapillaryLp.Steiner
