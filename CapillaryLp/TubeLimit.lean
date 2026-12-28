import CapillaryLp.LayerLimit
import Mathlib.MeasureTheory.Measure.Prokhorov

/-! # Weak continuity of the normal distribution on the outer layer -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {ι : Type} {𝓕 : Filter ι} {A : ι → ConvexBody V}

variable [MeasurableSpace V] [BorelSpace V] {f : BoundedContinuousFunction V ℝ}


def sample (K : ConvexBody V) (r : ℝ) (f : BoundedContinuousFunction V ℝ) :=
  (layer K r).indicator (fun x => f (unit (gap K x)))

theorem sample_meas (K : ConvexBody V) (r : ℝ) (f : BoundedContinuousFunction V ℝ) :
    Measurable (sample K r f) :=
  (f.continuous.measurable.comp (unit_meas.comp (gap_cont K).measurable)).indicator (layer_meas K r)

theorem sample_integral (K : ConvexBody V) (r : ℝ) (f : BoundedContinuousFunction V ℝ) :
    ∫ u, f u ∂tube K r = ∫ x, sample K r f x := by
  rw [sample,integral_indicator (layer_meas K r),tube,
    integral_map (unit_meas.comp (gap_cont K).measurable).aemeasurable
      f.continuous.aestronglyMeasurable]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem layer_control (h : dist P K < 1) (hx : x ∈ layer P r) :
    x ∈ (K : Set V) + closedBall (0:V) (r+1) := by
  refine ⟨_,foot_mem K x,gap K x,?_,add_sub_cancel _ _⟩
  rw [mem_closedBall_zero_iff]
  have he := (abs_le.mp (gap_change P K x)).1
  linarith only [h,he,hx.2]

omit [MeasurableSpace V] [BorelSpace V] in
theorem sample_bound (h : dist P K < 1) (x : V) :
    ‖sample P r f x‖ ≤ ((K : Set V) + closedBall (0:V) (r+1)).indicator (fun _ => ‖f‖) x := by
  unfold sample
  by_cases hx : x ∈ layer P r
  · rw [indicator_of_mem hx,indicator_of_mem (layer_control h hx)]
    exact f.norm_coe_le_norm _
  rw [indicator_of_notMem hx,norm_zero]
  exact indicator_nonneg (fun _ _ => norm_nonneg _) _

theorem sample_tendsto (hr : 0 < r) (hA : Tendsto A 𝓕 (𝓝 K)) :
    ∀ᵐ x, Tendsto (fun i => sample (A i) r f x) 𝓕 (𝓝 (sample K r f x)) := by
  have ha {s : Set V} (hs : Convex ℝ s) : ∀ᵐ x, x ∉ frontier s :=
    ae_iff.mpr (by simpa using hs.addHaar_frontier volume)
  filter_upwards [ha K.convex,ha (K.convex.thickening r)] with x hx hy
  have he := layer_tendsto hA hr hx hy
  by_cases hz : x ∈ layer K r
  · have hh := f.continuous.continuousAt.tendsto.comp
      ((unit_cont (norm_pos_iff.mp hz.1)).tendsto.comp (gap_tendsto hA x))
    rw [sample,indicator_of_mem hz]
    exact hh.congr' (he.mono fun i hi => (indicator_of_mem (hi.mpr hz) _).symm)
  rw [sample,indicator_of_notMem hz]
  exact tendsto_const_nhds.congr' (he.mono fun i hi =>
    (indicator_of_notMem (mt hi.mp hz) _).symm)

def finiteTube (K : ConvexBody V) (r : ℝ) : FiniteMeasure V := ⟨tube K r,inferInstance⟩

theorem tube_cont (hr : 0 < r) : Continuous (fun K : ConvexBody V => finiteTube K r) := by
  rw [continuous_iff_continuousAt]
  intro K
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  change Tendsto (fun P => ∫ u, f u ∂tube P r) (𝓝 K) (𝓝 (∫ u, f u ∂tube K r))
  simp_rw [sample_integral]
  have hc := K.isCompact.add (isCompact_closedBall (0:V) (r+1))
  refine tendsto_integral_filter_of_dominated_convergence
    (((K:Set V) + closedBall (0:V) (r+1)).indicator (fun _ => ‖f‖))
    (Eventually.of_forall fun P => (sample_meas P _ _).aestronglyMeasurable) ?_
    ((integrableOn_const hc.measure_lt_top.ne).integrable_indicator hc.measurableSet)
    (sample_tendsto hr tendsto_id)
  filter_upwards [ball_mem_nhds K zero_lt_one] with P hp
  exact Eventually.of_forall (sample_bound hp)

end CapillaryLp.Steiner
