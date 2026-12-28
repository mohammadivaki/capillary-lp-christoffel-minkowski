import CapillaryLp.Sector

/-! # Local parallel volume of a compact convex set -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable [MeasurableSpace V] [BorelSpace V]


def layer (K : ConvexBody V) (r : ℝ) := {x | 0 < ‖gap K x‖ ∧ ‖gap K x‖ < r}

theorem layer_meas (K : ConvexBody V) (r : ℝ) : MeasurableSet (layer K r) :=
  ((gap_cont K).norm.isOpen_preimage (Ioo 0 r) isOpen_Ioo).measurableSet

omit [MeasurableSpace V] [BorelSpace V] in
theorem layer_subset (K : ConvexBody V) (r : ℝ) :
    layer K r ⊆ (K : Set V) + closedBall (0:V) r := by
  intro x hx
  exact ⟨_,foot_mem K x,gap K x,mem_closedBall_zero_iff.mpr hx.2.le,add_sub_cancel _ _⟩

theorem layer_finite (K : ConvexBody V) (r : ℝ) : volume (layer K r) < ∞ :=
  (measure_mono (layer_subset K r)).trans_lt
    (K.isCompact.add (isCompact_closedBall _ _)).measure_lt_top

def tube (K : ConvexBody V) (r : ℝ) : Measure V :=
  (volume.restrict (layer K r)).map (unit ∘ gap K)

instance (K : ConvexBody V) (r : ℝ) : IsFiniteMeasure (tube K r) := by
  let _ : IsFiniteMeasure (volume.restrict (layer K r)) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact layer_finite _ _⟩
  unfold tube
  infer_instance

theorem tube_apply (K : ConvexBody V) (r : ℝ) (hW : MeasurableSet W) :
    tube K r W = volume (gap K ⁻¹' sector r W) := by
  rw [tube,Measure.map_apply (unit_meas.comp (gap_cont K).measurable) hW,
    Measure.restrict_apply ((unit_meas.comp (gap_cont K).measurable) hW)]
  congr 1
  ext x
  simp only [Function.comp_apply,mem_inter_iff,mem_preimage,layer,sector,mem_ofPred_eq]
  tauto

theorem tube_mass (K : ConvexBody V) (r : ℝ) : tube K r univ = volume (layer K r) := by
  rw [tube_apply _ _ .univ]
  simp [layer,sector]

theorem tube_support (K : ConvexBody V) (r : ℝ) :
    tube K r (sphere 0 1)ᶜ = 0 := by
  rw [tube_apply _ _ isClosed_sphere.measurableSet.compl]
  suffices gap K ⁻¹' sector r (sphere 0 1)ᶜ = ∅ by rw [this,measure_empty]
  exact eq_empty_iff_forall_notMem.mpr fun _ hx =>
    hx.2.2 (mem_sphere_zero_iff_norm.mpr (norm_unit (norm_pos_iff.mp hx.1)))

/-- The coefficient with index l corresponds to faces of codimension l + 1. -/
def Expansion (K : ConvexBody V) (B : ℕ → Measure V) : Prop :=
  ∀ r > 0, tube K r = ∑ l ∈ Finset.range (finrank ℝ V), coeff l r • B l

end CapillaryLp.Steiner
