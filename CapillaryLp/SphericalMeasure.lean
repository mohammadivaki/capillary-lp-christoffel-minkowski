import CapillaryLp.PolytopeArea
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-! # The Hausdorff normalization on the normal cones -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

open Convex

variable {p : V} {G : Set V}
variable [MeasurableSpace V] [BorelSpace V]

variable {L : Submodule ℝ V}

theorem angular_hausdorff (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :
    angular V = (μHE[finrank ℝ V - 1] : Measure V).restrict (sphere 0 1) :=
  TauCeti.euclideanHausdorffMeasure_restrict_sphere.symm

theorem surface_hausdorff (L : Submodule ℝ V) (hW : MeasurableSet W) :
    surface L W = μHE[finrank ℝ L - 1] (W ∩ sphere 0 1 ∩ (L:Set V)) := by
  rw [surface_apply L hW,angular_hausdorff,Measure.restrict_apply (measurable_subtypeVal hW)]
  have he : (sphere (0:L) 1) = Subtype.val ⁻¹' sphere (0:V) 1 := by
    ext x
    simp
  rw [he,← preimage_inter,isometry_subtypeVal.euclideanHausdorffMeasure_preimage,Subtype.range_coe]

theorem surface_eq (L : Submodule ℝ V) :
    surface L = (μHE[finrank ℝ L - 1] : Measure V).restrict (sphere 0 1 ∩ (L:Set V)) := by
  ext W hw
  rw [surface_hausdorff L hw,Measure.restrict_apply hw,inter_assoc]

theorem surface_normal (P : ConvexBody V) (hW : MeasurableSet W) (hs : W ⊆ sphere 0 1)
    (F : Set V) : surface (Dir F)ᗮ (normalCone (P : Set V) F ∩ W) =
    μHE[finrank ℝ V - 1 - dim F] (normalCone (P : Set V) F ∩ W) := by
  have he : dim F + finrank ℝ (Dir F)ᗮ = finrank ℝ V := (Dir F).finrank_add_finrank_orthogonal
  rw [surface_hausdorff _ ((isClosed_normalCone _ _).measurableSet.inter hW),
    inter_eq_left.mpr (inter_subset_right.trans hs),
    inter_eq_left.mpr (inter_subset_left.trans (normalCone_subset_orthogonal_vectorSpan _ _)),
    show finrank ℝ (Dir F)ᗮ - 1 = finrank ℝ V - 1 - dim F by omega]

def sphericalImage (P : ConvexBody V) (F : Set V) :=
  {u ∈ sphere (0:V) 1 | ∃ x ∈ F, x ∈ supportFaceSet (P : Set V) u}

omit [MeasurableSpace V] [BorelSpace V] in
theorem cone_image (hP : IsPolytope (P : Set V)) (hF : F ∈ kFaces hP k) :
    normalCone (P : Set V) F ∩ sphere 0 1 = sphericalImage P (intrinsicInterior ℝ F) := by
  obtain ⟨⟨hf,hn⟩,_⟩ := mem_kFaces.mp hF
  ext u
  constructor
  · rintro ⟨hu,hh⟩
    obtain ⟨x,hx⟩ := (intrinsicInterior_nonempty (hf.convex P.convex)).mpr hn
    exact ⟨hh,x,hx,hu (intrinsicInterior_subset hx)⟩
  rintro ⟨hh,x,hx,hu⟩
  refine ⟨?_,hh⟩
  rw [(eq_minimalFace_iff_mem_intrinsicInterior hP hf hu.1).mpr hx]
  exact minimalFace_subset (isFace_supportFaceSet _ _) hu

theorem lemma_3_8 (hP : IsPolytope (P : Set V)) (hk : k < finrank ℝ V) :
    (∀ W, MeasurableSet W → W ⊆ sphere 0 1 →
      areaMeasure P k W = ∑ F ∈ kFaces hP k,
        μHE[finrank ℝ V - 1 - k] (normalCone (P : Set V) F ∩ W) /
          (finrank ℝ V - 1).choose k * μHE[k] F) ∧
    (areaMeasure P k).support ⊆ ⋃ F ∈ kFaces hP k, normalCone (P : Set V) F ∩ sphere 0 1 ∧
    (⋃ F ∈ kFaces hP k, normalCone (P : Set V) F ∩ sphere 0 1) =
      ⋃ F ∈ kFaces hP k, sphericalImage P (intrinsicInterior ℝ F) := by
  refine ⟨?_,poly_support hP hk,iUnion₂_congr fun _ hf => cone_image hP hf⟩
  intro W hw hs
  rw [poly_area hP hk hw]
  exact Finset.sum_congr rfl fun F hf => by
    rw [surface_normal P hw hs,(mem_kFaces.mp hf).2]

end CapillaryLp.Steiner
