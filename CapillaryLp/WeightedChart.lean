import CapillaryLp.PatchArea

/-! # Integration of a density on a parametrized cap -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

variable {f g : E n → ℝ} {e : E n → E (n+1)} {W : Set (E (n+1))}

def push (R : ℝ) (e : E n → E (n+1)) (f : E n → ℝ) :=
  ((volume.restrict (disk n R)).withDensity (fun x => ENNReal.ofReal (f x))).map e

theorem push_apply (he : MeasurableEmbedding e) (hW : MeasurableSet W) :
    push R e f W = ∫⁻ x in e ⁻¹' W ∩ disk n R, ENNReal.ofReal (f x) := by
  rw [push,he.map_apply,withDensity_apply _ (he.measurable hW),
    Measure.restrict_restrict (he.measurable hW)]

theorem push_integral (he : MeasurableEmbedding e) (hf : ContinuousOn f (disk n R))
    (hp : ∀ x ∈ disk n R, 0 ≤ f x) (hW : MeasurableSet W) :
    push R e f W = ENNReal.ofReal (∫ x in e ⁻¹' W ∩ disk n R, f x) := by
  rw [push_apply he hW,ofReal_integral_eq_lintegral_ofReal
    ((hf.integrableOn_compact (disk_compact n R)).mono_set inter_subset_right)]
  exact (ae_restrict_mem ((he.measurable hW).inter measurableSet_closedBall)).mono
    fun _ hx => hp _ hx.2

theorem push_finite (he : MeasurableEmbedding e) (hf : ContinuousOn f (disk n R))
    (hp : ∀ x ∈ disk n R, 0 ≤ f x) : IsFiniteMeasure (push R e f) :=
  ⟨by rw [push_integral he hf hp MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩

theorem push_image (he : MeasurableEmbedding e) (hf : ContinuousOn f (disk n R))
    (hp : ∀ x ∈ disk n R, 0 ≤ f x) (hs : S ⊆ disk n R) (hm : MeasurableSet S) :
    (push R e f).real (e '' S) = ∫ x in S, f x := by
  rw [measureReal_def,push_integral he hf hp (he.measurableSet_image' hm),
    Set.preimage_image_eq _ he.injective,inter_eq_self_of_subset_left hs,
    ENNReal.toReal_ofReal (setIntegral_nonneg hm (fun x hx => hp _ (hs hx)))]

theorem push_restrict (he : MeasurableEmbedding e) (hf : ContinuousOn f (disk n R))
    (hp : ∀ x ∈ disk n R, 0 ≤ f x) {μ : Measure (E (n+1))}
    (hμ : ∀ S ⊆ disk n R, MeasurableSet S →
      μ (e '' S) ≠ ⊤ ∧ μ.real (e '' S) = ∫ x in S, f x) :
    push R e f = μ.restrict (e '' disk n R) := by
  ext W hW
  rw [push_integral he hf hp hW,Measure.restrict_apply hW]
  obtain ⟨ha,hb⟩ := hμ (e ⁻¹' W ∩ disk n R) inter_subset_right
    ((he.measurable hW).inter measurableSet_closedBall)
  rw [← hb,measureReal_def,ENNReal.ofReal_toReal ha,image_preimage_inter]

theorem push_weight (he : MeasurableEmbedding e) (hf : ContinuousOn f (disk n R))
    (hp : ∀ x ∈ disk n R, 0 ≤ f x) {F : E (n+1) → ℝ}
    (hF : ∀ x ∈ disk n R, g x = f x * F (e x)) :
    push R e g = (push R e f).withDensity (fun z => ENNReal.ofReal (F z)) := by
  ext W hW
  rw [push_apply he hW,withDensity_apply _ hW,push,Measure.restrict_map he.measurable hW,
    he.lintegral_map,restrict_withDensity (he.measurable hW),
    Measure.restrict_restrict (he.measurable hW)]
  have hm := (he.measurable hW).inter (measurableSet_closedBall (x:=(0:E n)) (ε:=R))
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    ((hf.mono inter_subset_right).aemeasurable hm).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun hm fun x hx => ?_
  rw [hF _ hx.2,ENNReal.ofReal_mul (hp _ hx.2)]
  rfl

end CapillaryLp

