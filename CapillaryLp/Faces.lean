import CapillaryLp.FaceVolume
import CapillaryLp.Tube

/-! # Partition of the outer layer by the face containing the nearest point -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

open Convex

variable {p : V} {G : Set V}


def pieces (P : ConvexBody V) (r : ℝ) (W F : Set V) :=
  {x | foot P x ∈ intrinsicInterior ℝ F ∧ gap P x ∈ sector r W}

def faces (hP : IsPolytope (P : Set V)) : Finset (Set V) :=
  (hP.finite_faces.subset
    (show {F : Set V | IsFace (P : Set V) F ∧ F.Nonempty} ⊆ {F | IsFace (P : Set V) F}
      from fun _ h => h.1)).toFinset

omit [FiniteDimensional ℝ V] in
@[simp] theorem mem_faces {hP : IsPolytope (P : Set V)} :
    F ∈ faces hP ↔ IsFace (P : Set V) F ∧ F.Nonempty := Set.Finite.mem_toFinset _

theorem piece_face (hP : IsPolytope (P : Set V)) (hF : IsFace (P : Set V) F)
    (hx : x ∈ pieces P r W F) : F = minimalFace (P : Set V) (foot P x) :=
  (eq_minimalFace_iff_mem_intrinsicInterior hP hF (foot_mem _ _)).mpr hx.1

theorem piece_cone (hP : IsPolytope (P : Set V)) (hF : IsFace (P : Set V) F)
    (hx : x ∈ pieces P r W F) : gap P x ∈ normalCone (P : Set V) F := by
  rw [piece_face hP hF hx]
  exact minimalFace_subset (isFace_supportFaceSet _ _) (foot_support _ _)

theorem pieces_disjoint (hP : IsPolytope (P : Set V)) (r : ℝ) (W : Set V) :
    (↑(faces hP) : Set (Set V)).PairwiseDisjoint (pieces P r W) := by
  intro F hF G hG h
  exact disjoint_left.mpr fun _ hx hy =>
    h ((piece_face hP (mem_faces.mp hF).1 hx).trans (piece_face hP (mem_faces.mp hG).1 hy).symm)

theorem pieces_union (hP : IsPolytope (P : Set V)) (r : ℝ) (W : Set V) :
    ⋃ F ∈ faces hP, pieces P r W F = gap P ⁻¹' sector r W := by
  ext x
  constructor
  · intro hx
    obtain ⟨_,_,hh⟩ := mem_iUnion₂.mp hx
    exact hh.2
  intro hx
  have hp := foot_mem P x
  exact mem_iUnion₂.mpr ⟨minimalFace (P : Set V) (foot P x),
    mem_faces.mpr ⟨isFace_minimalFace hP hp,minimalFace_nonempty _ _⟩,
    mem_intrinsicInterior_minimalFace hP hp,hx⟩

omit [FiniteDimensional ℝ V] in
theorem sector_submodule {L : Submodule ℝ V} {w : L} :
    w ∈ sector r (Subtype.val ⁻¹' W) ↔ (w:V) ∈ sector r W := Iff.rfl

theorem pieces_product [MeasurableSpace V] [BorelSpace V] (hP : IsPolytope (P : Set V))
    (hF : IsFace (P : Set V) F) (hp : p ∈ F) (r : ℝ) (W : Set V) :
    pieces P r W F = (Dir F).measurableEquivProd p ⁻¹'
      ((chart F p ⁻¹' intrinsicInterior ℝ F) ×ˢ
        sector r (Subtype.val ⁻¹' (normalCone (P : Set V) F ∩ W))) := by
  let e := (Dir F).measurableEquivProd p
  ext x
  constructor
  · intro hx
    have hc := piece_cone hP hF hx
    have hv : foot P x - p ∈ Dir F := vsub_mem_vectorSpan ℝ (intrinsicInterior_subset hx.1) hp
    have hw : gap P x ∈ (Dir F)ᗮ := normalCone_subset_orthogonal_vectorSpan _ _ hc
    let a : Dir F := ⟨foot P x - p,hv⟩
    let b : (Dir F)ᗮ := ⟨gap P x,hw⟩
    have he : e x = (a,b) := by
      apply e.symm.injective
      rw [MeasurableEquiv.symm_apply_apply]
      change x = (foot P x - p + (x - foot P x)) + p
      abel
    rw [mem_preimage,he]
    refine ⟨?_,sector_submodule.mpr ⟨hx.2.1,hx.2.2.1,
      smul_mem_normalCone (by positivity) hc,hx.2.2.2⟩⟩
    change foot P x - p + p ∈ intrinsicInterior ℝ F
    rw [sub_add_cancel]
    exact hx.1
  intro hx
  let a := chart F p (e x).1
  let b := ((e x).2 : V)
  have he : a + b = x := (Dir F).measurableEquivProd_fst_add_add_snd p x
  have ha : a ∈ intrinsicInterior ℝ F := hx.1
  have hb : b ∈ sector r (normalCone (P : Set V) F ∩ W) := sector_submodule.mp hx.2
  have hn : b ∈ normalCone (P : Set V) F := by
    simpa only [norm_smul_unit] using smul_mem_normalCone (norm_nonneg b) hb.2.2.1
  have hs : a ∈ supportFaceSet (P : Set V) b := hn (intrinsicInterior_subset ha)
  rw [← he]
  exact ⟨(foot_add hs).symm ▸ ha,(gap_add hs).symm ▸
    (show b ∈ sector r W from ⟨hb.1,hb.2.1,hb.2.2.2⟩)⟩

end CapillaryLp.Steiner
