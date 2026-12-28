import CapillaryLp.LocalArea

/-! # The area measure of a polytope, including lower-dimensional polytopes -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

open Convex

variable {p : V} {G : Set V}
variable [MeasurableSpace V] [BorelSpace V]


def kFaces (hP : IsPolytope (P : Set V)) (k : ℕ) := (faces hP).filter (fun F => dim F = k)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem mem_kFaces {hP : IsPolytope (P : Set V)} :
    F ∈ kFaces hP k ↔ (IsFace (P : Set V) F ∧ F.Nonempty) ∧ dim F = k := by
  rw [kFaces,Finset.mem_filter,mem_faces]

theorem poly_area (hP : IsPolytope (P : Set V)) (hk : k < finrank ℝ V)
    (hW : MeasurableSet W) :
    areaMeasure P k W = ∑ F ∈ kFaces hP k,
      surface (Dir F)ᗮ (normalCone (P : Set V) F ∩ W) / (finrank ℝ V - 1).choose k * μHE[k] F := by
  have he := (expansion P).unique (poly_expansion hP)
    (show finrank ℝ V - 1 - k < finrank ℝ V by omega)
  have he' : (faces hP).filter (fun F => dim F + (finrank ℝ V - 1 - k) + 1 = finrank ℝ V) =
      kFaces hP k := by
    ext F
    simp only [kFaces,Finset.mem_filter]
    exact and_congr_right fun _ => by omega
  rw [area_apply P hk,he,polyCoeff_apply _ _ hW,he',div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun F hf => ?_
  rw [(mem_kFaces.mp hf).2,div_eq_mul_inv]
  ac_rfl

theorem poly_support (hP : IsPolytope (P : Set V)) (hk : k < finrank ℝ V) :
    (areaMeasure P k).support ⊆ ⋃ F ∈ kFaces hP k, normalCone (P : Set V) F ∩ sphere 0 1 := by
  let S := ⋃ F ∈ kFaces hP k, normalCone (P : Set V) F
  have hc : IsClosed S := (kFaces hP k).finite_toSet.isClosed_biUnion
    (fun _ _ => isClosed_normalCone _ _)
  have hz : areaMeasure P k Sᶜ = 0 := by
    rw [poly_area hP hk hc.measurableSet.compl]
    apply Finset.sum_eq_zero
    intro F hf
    have hh : normalCone (P : Set V) F ⊆ S := subset_iUnion₂_of_subset F hf (Subset.refl _)
    rw [show normalCone (P : Set V) F ∩ Sᶜ = ∅ from eq_empty_iff_forall_notMem.mpr
      (fun _ hx => hx.2 (hh hx.1)),measure_empty,ENNReal.zero_div,zero_mul]
  have hs := Measure.support_subset_of_isClosed (μ:=areaMeasure P k) hc (ae_iff.mpr hz)
  intro x hx
  obtain ⟨F,hF,hn⟩ := mem_iUnion₂.mp (hs hx)
  exact mem_iUnion₂.mpr ⟨F,hF,hn,area_support P k hx⟩

/-- Lemma 3.8 of arXiv:2512.15464v3. -/
theorem lemma_3_8_surface (hP : IsPolytope (P : Set V)) (hk : k < finrank ℝ V) :
    (∀ W, MeasurableSet W → areaMeasure P k W = ∑ F ∈ kFaces hP k,
      surface (Dir F)ᗮ (normalCone (P : Set V) F ∩ W) / (finrank ℝ V - 1).choose k * μHE[k] F) ∧
    (areaMeasure P k).support ⊆ ⋃ F ∈ kFaces hP k, normalCone (P : Set V) F ∩ sphere 0 1 :=
  ⟨fun _ hW => poly_area hP hk hW,poly_support hP hk⟩

end CapillaryLp.Steiner
