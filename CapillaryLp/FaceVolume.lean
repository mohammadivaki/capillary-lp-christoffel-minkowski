import CapillaryLp.PolarVolume
import TauCeti.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.Measure
import Mathlib.Geometry.Euclidean.Volume.Measure

/-! # Relative interior and Euclidean volume in the affine span of a face -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {p : V}

abbrev Dir (F : Set V) := vectorSpan ℝ F
abbrev dim (F : Set V) := finrank ℝ (Dir F)
def chart (F : Set V) (p : V) (a : Dir F) : V := (a:V) + p

theorem chart_iso (F : Set V) (p : V) : Isometry (chart F p) :=
  Isometry.of_dist_eq (fun _ _ => dist_add_right _ _ _)

theorem chart_range (hp : p ∈ F) : range (chart F p) = (affineSpan ℝ F : Set V) := by
  ext x
  have hh := subset_affineSpan ℝ F hp
  constructor
  · rintro ⟨a,rfl⟩
    exact AffineSubspace.vadd_mem_of_mem_direction (by rw [direction_affineSpan]; exact a.2) hh
  intro hx
  have hv := AffineSubspace.vsub_mem_direction hx hh
  rw [direction_affineSpan] at hv
  exact ⟨⟨x - p,hv⟩,sub_add_cancel x p⟩

theorem chart_interior (hp : p ∈ F) (a : Dir F) :
    a ∈ interior (chart F p ⁻¹' F) ↔ chart F p a ∈ intrinsicInterior ℝ F := by
  rw [TauCeti.mem_intrinsicInterior_iff_eventually,mem_interior_iff_mem_nhds]
  have hi := chart_iso F p
  have ha (b) : chart F p b ∈ affineSpan ℝ F :=
    show chart F p b ∈ (affineSpan ℝ F : Set V) from chart_range hp ▸ mem_range_self b
  constructor
  · intro h
    obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
    refine ⟨ha _,eventually_nhds_iff.mpr ⟨ε,hε,?_⟩⟩
    intro x hx hx'
    obtain ⟨b,rfl⟩ := (show x ∈ range (chart F p) by rw [chart_range hp]; exact hx')
    exact he (mem_ball.mpr ((hi.dist_eq _ _).symm.trans_lt hx))
  intro h
  exact (hi.continuous.tendsto a).eventually h.2 |>.mono fun b hb => hb (ha b)

theorem chart_convex (hF : Convex ℝ F) (p : V) : Convex ℝ (chart F p ⁻¹' F) := by
  intro a ha b hb s t hs ht he
  have h := hF (show chart F p a ∈ F from ha) (show chart F p b ∈ F from hb) hs ht he
  change (s • (a:V) + t • (b:V)) + p ∈ F
  convert h using 1
  unfold chart
  rw [smul_add,smul_add,add_add_add_comm,← add_smul,he,one_smul]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem chart_volume (hp : p ∈ F) (hF : Convex ℝ F) :
    volume (chart F p ⁻¹' intrinsicInterior ℝ F) = μHE[dim F] F := by
  let S := chart F p ⁻¹' F
  have he : chart F p ⁻¹' intrinsicInterior ℝ F = interior S :=
    Set.ext (fun a => (chart_interior hp a).symm)
  have he' : volume (interior S) = volume S := by
    have hh := (chart_convex hF p).addHaar_frontier volume
    apply measure_congr
    filter_upwards [ae_iff.mpr (show volume {x | ¬ x ∉ frontier S} = 0 by simpa [S] using hh)]
      with x hx
    exact ⟨fun h => interior_subset h,fun h => by
      by_contra ht
      exact hx ⟨subset_closure h,ht⟩⟩
  rw [he,he',← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  change μHE[dim F] (chart F p ⁻¹' F) = _
  rw [(chart_iso F p).euclideanHausdorffMeasure_preimage,chart_range hp,
    inter_eq_left.mpr (subset_affineSpan ℝ F)]

end CapillaryLp.Steiner
