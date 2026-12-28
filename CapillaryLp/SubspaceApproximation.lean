import CapillaryLp.AreaLimit
import CapillaryLp.SubspaceSupport
import CapillaryLp.PolytopeDensity

/-! # The case m = k in Theorem 3.11 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module Convex
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {L : Submodule ℝ V} {r : ℝ}

/-- The approximating polytopes contain the origin and a basis for the limiting span. -/
theorem inscribed_in_span (hK : symmetric K) (hl : L = Submodule.span ℝ (K : Set V))
    (hr : 0 < r) :
    ∃ P : ConvexBody V, IsPolytope (P : Set V) ∧ Dir (P : Set V) = L ∧ P ≤ K ∧ dist P K ≤ r := by
  obtain ⟨x,hx⟩ := K.nonempty
  have hz : (0:V) ∈ (K : Set V) := by
    simpa only [midpoint_self_neg] using K.convex.midpoint_mem hx (hK _ hx)
  obtain ⟨T,hT,_,ht,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ (K : Set V)
  obtain ⟨S,hS,hf,hb⟩ := K.isCompact.finite_cover_balls hr
  let U := insert (0:V) ((T : Set V) ∪ S)
  have hU : U ⊆ K := insert_subset hz (union_subset hT hS)
  have hfin : U.Finite := (T.finite_toSet.union hf).insert _
  let P : ConvexBody V := ⟨convexHull ℝ U,convex_convexHull _ _,
    hfin.isCompact_convexHull ℝ,(insert_nonempty _ _).convexHull⟩
  have he : P ≤ K := convexHull_min hU K.convex
  have hP : U ⊆ P := subset_convexHull ℝ U
  refine ⟨P,⟨hfin.toFinset,by rw [Set.Finite.coe_toFinset]; rfl⟩,?_,he,?_⟩
  · have h0 : (0:V) ∈ (P : Set V) := hP (mem_insert _ _)
    rw [Dir,vectorSpan_eq_span_vsub_set_right ℝ h0,hl]
    simp only [vsub_eq_sub,sub_zero,image_id']
    refine le_antisymm (Submodule.span_mono he) ?_
    rw [← ht]
    exact Submodule.span_mono (fun _ hy => hP (mem_insert_of_mem _ (Or.inl hy)))
  rw [← P.hausdorffDist_coe]
  refine hausdorffDist_le_of_infDist hr.le (fun x hx => ?_) (fun x hx => ?_)
  · rw [infDist_zero_of_mem (he hx)]
    exact hr.le
  obtain ⟨y,hy,hy'⟩ := mem_iUnion₂.mp (hb hx)
  exact (infDist_le_dist_of_mem (show y ∈ P from hP (mem_insert_of_mem _ (Or.inr hy)))).trans
    (mem_ball.mp hy').le

variable [MeasurableSpace V] [BorelSpace V]

/-- Corollary 3.9 for polytopes, from the normal cones in Lemma 3.8. -/
theorem corollary_3_9_polytope (hP : IsPolytope (P : Set V)) (hp : Dir (P : Set V) = L)
    (hl : finrank ℝ L < finrank ℝ V) :
    (∀ W, MeasurableSet W → W ⊆ sphere 0 1 →
      areaMeasure P (finrank ℝ L) W =
        μHE[finrank ℝ V - 1 - finrank ℝ L] ((Lᗮ : Set V) ∩ W) /
          (finrank ℝ V - 1).choose (finrank ℝ L) * μHE[finrank ℝ L] (P : Set V)) ∧
    (areaMeasure P (finrank ℝ L)).support ⊆ sphere 0 1 ∩ (Lᗮ : Set V) := by
  have he : kFaces hP (finrank ℝ L) = {(P : Set V)} := by
    ext F
    rw [Finset.mem_singleton,mem_kFaces]
    constructor
    · rintro ⟨⟨hf,hn⟩,hd⟩
      by_contra ht
      have h := isFace_iff.mp hf
      have hh := TauCeti.finrank_vectorSpan_lt_of_disjoint_intrinsicInterior
        (h.convex P.convex) hn h.subset (disjoint_left.mpr fun _ hx hy =>
          ht (h.eq_of_mem_intrinsicInterior (intrinsicInterior_subset hx) hy))
      change dim F < finrank ℝ (Dir (P : Set V)) at hh
      rw [hd,hp] at hh
      exact lt_irrefl _ hh
    rintro rfl
    exact ⟨⟨isFace_self _,P.nonempty⟩,by rw [dim,hp]⟩
  have hn : normalCone (P : Set V) (P : Set V) = (Lᗮ : Set V) :=
    (normalCone_self_eq_orthogonal_vectorSpan _).trans (by rw [← hp])
  obtain ⟨ha,hs,_⟩ := lemma_3_8 hP hl
  constructor
  · intro W hw hu
    rw [ha W hw hu,he,Finset.sum_singleton,hn]
  intro u hu
  obtain ⟨F,hF,h⟩ := mem_iUnion₂.mp (hs hu)
  rw [he,Finset.mem_singleton] at hF
  rw [hF,hn] at h
  exact ⟨h.2,h.1⟩

theorem poly_top_support (hP : IsPolytope (P : Set V)) (hp : Dir (P : Set V) = L)
    (hl : finrank ℝ L < finrank ℝ V) :
    (areaMeasure P (finrank ℝ L)).support ⊆ sphere 0 1 ∩ (Lᗮ : Set V) :=
  (corollary_3_9_polytope hP hp hl).2

/-- Weak convergence passes the support inclusion from polytopes to the limit. -/
theorem top_support_by_polytopes (hK : symmetric K) (hl : L = Submodule.span ℝ (K : Set V))
    (hd : finrank ℝ L < finrank ℝ V) :
    (areaMeasure K (finrank ℝ L)).support ⊆ sphere 0 1 ∩ (Lᗮ : Set V) := by
  choose P hP hp _ ha using fun i : ℕ =>
    inscribed_in_span hK hl (show 0 < 1 / ((i:ℝ)+1) by positivity)
  have ht : Tendsto P atTop (𝓝 K) :=
    tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ha
      tendsto_one_div_add_atTop_nhds_zero_nat)
  have hc : IsClosed (sphere (0:V) 1 ∩ (Lᗮ : Set V)) :=
    isClosed_sphere.inter (Lᗮ : Submodule ℝ V).isClosed_of_finiteDimensional
  apply Measure.support_subset_of_isClosed hc
  apply ae_iff.mpr
  apply nonpos_iff_eq_zero.mp
  apply area_limit_open ht hc.isOpen_compl
  exact Eventually.of_forall fun i => (measure_mono_null
    (compl_subset_compl.mpr (poly_top_support (hP i) (hp i) hd)) Measure.measure_compl_support).le

end CapillaryLp.Steiner
