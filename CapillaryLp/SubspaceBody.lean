import CapillaryLp.DistanceIntegral

/-! # The nearest point in a convex subset of a linear subspace -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}


omit [FiniteDimensional ℝ V] in
def ambient {L : Submodule ℝ V} (H : ConvexBody L) : ConvexBody V :=
  ⟨Subtype.val '' (H : Set L),H.convex.linear_image L.subtype,
    H.isCompact.image continuous_subtypeVal,H.nonempty.image _⟩

omit [FiniteDimensional ℝ V] in
theorem ambient_mem (H : ConvexBody L) (x : L) : (x:V) ∈ ambient H ↔ x ∈ H :=
  Subtype.val_injective.mem_set_image

omit [FiniteDimensional ℝ V] in
theorem ambient_subset (H : ConvexBody L) : (ambient H : Set V) ⊆ L := by
  rintro _ ⟨x,_,rfl⟩
  exact x.2

theorem subspace_rep (h : (K : Set V) ⊆ L) : ∃ H : ConvexBody L, ambient H = K := by
  have hn : (Subtype.val ⁻¹' (K:Set V) : Set L).Nonempty := by
    obtain ⟨x,hx⟩ := K.nonempty
    exact ⟨⟨x,h hx⟩,hx⟩
  have hc : IsCompact (Subtype.val ⁻¹' (K:Set V) : Set L) :=
    isometry_subtypeVal.isClosedEmbedding.isCompact_preimage K.isCompact
  let H : ConvexBody L := ⟨_,K.convex.linear_preimage L.subtype,hc,hn⟩
  refine ⟨H,ConvexBody.ext ?_⟩
  exact image_preimage_eq_of_subset (fun x hx => ⟨⟨x,h hx⟩,rfl⟩)

theorem ambient_foot (H : ConvexBody L) (y : L) (z : Lᗮ) :
    foot (ambient H) ((z:V)+y) = ((foot H y : L):V) := by
  have hm : (z:V)+y ∈ unpSet (ambient H : Set V) := by
    rw [unpSet_eq_univ_of_isClosed_convex (ambient H).nonempty (ambient H).isClosed
      (ambient H).convex]
    exact mem_univ _
  apply (eq_nearestPointProj_of_mem_unpSet hm _).symm
  refine (mem_metricProjSet_iff_inner_le_zero (ambient H).convex).mpr
    ⟨(ambient_mem _ _).mpr (foot_mem _ _),?_⟩
  rintro _ ⟨u,hu,rfl⟩
  have hz : ⟪(u:V) - foot H y,(z:V)⟫ = 0 :=
    (L.mem_orthogonal z).mp z.property _ (L.sub_mem u.2 (foot H y).2)
  rw [add_sub_assoc,inner_add_left,real_inner_comm _ (z:V),hz,zero_add]
  exact gap_normal hu y

theorem ambient_gap (H : ConvexBody L) (y : L) (z : Lᗮ) :
    gap (ambient H) ((z:V)+y) = ((gap H y : L):V) + (z:V) := by
  rw [gap,ambient_foot,add_sub_assoc,add_comm]
  rfl

variable [MeasurableSpace V] [BorelSpace V] {f : V → ℝ≥0∞}

theorem ambient_volume (H : ConvexBody L) :
    μHE[finrank ℝ L] (ambient H : Set V) = volume (H : Set L) := by
  rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  exact isometry_subtypeVal.euclideanHausdorffMeasure_image _

def marginal (L : Submodule ℝ V) (f : V → ℝ≥0∞) (y : L) :=
  ∫⁻ z : Lᗮ, f ((y:V) + (z:V))

theorem marginal_meas (L : Submodule ℝ V) (hf : Measurable f) :
    Measurable (marginal L f) := by
  apply Measurable.lintegral_prod_right
  exact hf.comp ((measurable_subtypeVal.comp measurable_fst).add
    (measurable_subtypeVal.comp measurable_snd))

theorem ambient_integral (H : ConvexBody L) (hf : Measurable f) :
    ∫⁻ x, f (gap (ambient H) x) = ∫⁻ y : L, marginal L f (gap H y) := by
  rw [L.lintegral_eq_lintegral_lintegral_add (g:=fun x => f (gap (ambient H) x)) (hf.comp (gap_cont (ambient H)).measurable).aemeasurable]
  simp_rw [ambient_gap]
  exact lintegral_lintegral_swap (hf.comp
    ((((measurable_subtypeVal.comp (gap_cont H).measurable).comp measurable_snd)).add
      (measurable_subtypeVal.comp measurable_fst))).aemeasurable

end CapillaryLp.Steiner
