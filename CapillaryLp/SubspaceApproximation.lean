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
theorem poly_top_support (hP : IsPolytope (P : Set V)) (hp : Dir (P : Set V) = L)
    (hl : finrank ℝ L < finrank ℝ V) :
    (areaMeasure P (finrank ℝ L)).support ⊆ sphere 0 1 ∩ (Lᗮ : Set V) := by
  intro u hu
  obtain ⟨F,hF,hn,hs⟩ := mem_iUnion₂.mp ((lemma_3_8 hP hl).2.1 hu)
  obtain ⟨⟨hf,_⟩,hd⟩ := mem_kFaces.mp hF
  have hsub : F ⊆ (P : Set V) := (isFace_iff.mp hf).subset
  have he : Dir F = L := Submodule.eq_of_le_of_finrank_le
    ((vectorSpan_mono ℝ hsub).trans hp.le) hd.ge
  exact ⟨hs,he ▸ normalCone_subset_orthogonal_vectorSpan _ _ hn⟩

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
