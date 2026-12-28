import CapillaryLp.Faces

/-! # The contribution from a single face -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

open Convex

variable {p : V} {G : Set V}
variable [MeasurableSpace V] [BorelSpace V]


/-- Surface measure on the unit sphere of L, viewed as a measure on the ambient space. -/
def surface (L : Submodule ℝ V) : Measure V := (angular L).map Subtype.val

instance (L : Submodule ℝ V) : IsFiniteMeasure (surface L) := by unfold surface; infer_instance

theorem surface_apply (L : Submodule ℝ V) (hW : MeasurableSet W) :
    surface L W = angular L (Subtype.val ⁻¹' W) := Measure.map_apply measurable_subtypeVal hW

theorem surface_zero {L : Submodule ℝ V} (hL : finrank ℝ L = 0) : surface L = 0 := by
  rw [surface,angular,(Measure.toSphere_eq_zero_iff_finrank volume).mpr hL,
    Measure.map_zero,Measure.map_zero]

def contribution (P : ConvexBody V) (F : Set V) : Measure V :=
  μHE[dim F] F • (surface (Dir F)ᗮ).restrict (normalCone (P : Set V) F)

theorem contribution_apply (P : ConvexBody V) (F : Set V) (hW : MeasurableSet W) :
    contribution P F W = μHE[dim F] F * surface (Dir F)ᗮ (normalCone (P : Set V) F ∩ W) := by
  rw [contribution,smul_apply,Measure.restrict_apply hW,inter_comm,smul_eq_mul]

theorem contribution_top (P : ConvexBody V) (h : dim F = finrank ℝ V) :
    contribution P F = 0 := by
  have he := (Dir F).finrank_add_finrank_orthogonal
  change dim F + finrank ℝ (Dir F)ᗮ = _ at he
  rw [h] at he
  rw [contribution,surface_zero (show finrank ℝ (Dir F)ᗮ = 0 by omega),Measure.restrict_zero,
    smul_zero]

theorem pieces_meas (hP : IsPolytope (P : Set V)) (hF : F ∈ faces hP) (r : ℝ)
    (hW : MeasurableSet W) : MeasurableSet (pieces P r W F) := by
  obtain ⟨hf,p,hp⟩ := mem_faces.mp hF
  rw [pieces_product hP hf hp]
  have hi : chart F p ⁻¹' intrinsicInterior ℝ F = interior (chart F p ⁻¹' F) :=
    Set.ext (fun a => (chart_interior hp a).symm)
  rw [hi]
  exact ((Dir F).measurableEquivProd p).measurable (isOpen_interior.measurableSet.prod
    (sector_meas _ (measurable_subtypeVal ((isClosed_normalCone _ _).measurableSet.inter hW))))

theorem pieces_volume (hP : IsPolytope (P : Set V)) (hF : F ∈ faces hP) (hr : 0 < r)
    (hW : MeasurableSet W) :
    volume (pieces P r W F) = coeff (finrank ℝ (Dir F)ᗮ - 1) r * contribution P F W := by
  obtain ⟨hf,p,hp⟩ := mem_faces.mp hF
  have hm := (isClosed_normalCone (P : Set V) F).measurableSet.inter hW
  rw [pieces_product hP hf hp,Submodule.volume_preimage_measurableEquivProd_prod,
    chart_volume hp (hf.convex P.convex),sector_volume hr (measurable_subtypeVal hm),
    contribution_apply _ _ hW,surface_apply _ hm,mul_left_comm]

theorem tube_pieces (hP : IsPolytope (P : Set V)) (hr : 0 < r) :
    tube P r = ∑ F ∈ faces hP, coeff (finrank ℝ (Dir F)ᗮ - 1) r • contribution P F := by
  ext W hw
  rw [tube_apply _ _ hw,← pieces_union hP,measure_biUnion_finset (pieces_disjoint hP r W)
    (fun _ hf => pieces_meas hP hf _ hw),sum_apply]
  exact Finset.sum_congr rfl fun F hf => pieces_volume hP hf hr hw

end CapillaryLp.Steiner
