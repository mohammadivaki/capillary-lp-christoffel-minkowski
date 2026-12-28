import CapillaryLp.AmbientExpansion
import CapillaryLp.SphericalMeasure

/-! # Vanishing and concentration in the limiting dimension -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}
variable [MeasurableSpace V] [BorelSpace V] {f : V → ℝ≥0∞}


theorem area_vanish (hs : (K : Set V) ⊆ L) (hk : finrank ℝ L < k) : areaMeasure K k = 0 := by
  by_cases hd : k < finrank ℝ V
  · obtain ⟨H,rfl⟩ := subspace_rep hs
    have hc := L.finrank_add_finrank_orthogonal
    have he : finrank ℝ Lᗮ = (finrank ℝ Lᗮ-1)+1 := by omega
    rw [areaMeasure,ite_eq_left hd,ambient_term H he (by omega),embedded,ite_eq_left (by omega),
      smul_zero]
  rw [areaMeasure,ite_eq_right hd]

theorem lemma_3_7 (K : ConvexBody V)
    (hk : finrank ℝ (Submodule.span ℝ (K : Set V)) < k) : areaMeasure K k = 0 :=
  area_vanish Submodule.subset_span hk

theorem top_area (hs : (K : Set V) ⊆ L) (hl : finrank ℝ L < finrank ℝ V) :
    areaMeasure K (finrank ℝ L) =
      (μHE[finrank ℝ L] (K : Set V) / (finrank ℝ V - 1).choose (finrank ℝ L)) • surface Lᗮ := by
  obtain ⟨H,rfl⟩ := subspace_rep hs
  have hc := L.finrank_add_finrank_orthogonal
  have he : finrank ℝ Lᗮ = (finrank ℝ V-1-finrank ℝ L) + 1 := by omega
  rw [areaMeasure,ite_eq_left hl,ambient_term H he (by omega),embedded_top,
    ambient_volume,smul_smul,div_eq_mul_inv,mul_comm]

theorem top_support (hs : (K : Set V) ⊆ L) (hl : finrank ℝ L < finrank ℝ V) :
    (areaMeasure K (finrank ℝ L)).support ⊆ sphere 0 1 ∩ (Lᗮ : Set V) := by
  have hc : IsClosed (sphere (0:V) 1 ∩ (Lᗮ : Set V)) :=
    isClosed_sphere.inter (Lᗮ : Submodule ℝ V).isClosed_of_finiteDimensional
  apply Measure.support_subset_of_isClosed hc
  apply ae_iff.mpr
  change areaMeasure K (finrank ℝ L) (sphere 0 1 ∩ (Lᗮ:Set V))ᶜ = 0
  rw [top_area hs hl,smul_apply,surface_eq,Measure.restrict_apply hc.measurableSet.compl,
    compl_inter_self,measure_empty,smul_zero]

/-- Corollary 3.9 for every compact convex subset of a proper subspace. -/
theorem corollary_3_9 (hs : (K : Set V) ⊆ L) (hl : finrank ℝ L < finrank ℝ V) :
    (∀ W, MeasurableSet W → W ⊆ sphere 0 1 →
      areaMeasure K (finrank ℝ L) W =
        μHE[finrank ℝ V - 1 - finrank ℝ L] ((Lᗮ : Set V) ∩ W) /
          (finrank ℝ V - 1).choose (finrank ℝ L) * μHE[finrank ℝ L] (K : Set V)) ∧
    (areaMeasure K (finrank ℝ L)).support ⊆ sphere 0 1 ∩ (Lᗮ : Set V) := by
  refine ⟨?_,top_support hs hl⟩
  intro W hw he
  have hc := L.finrank_add_finrank_orthogonal
  rw [top_area hs hl,smul_apply,smul_eq_mul,surface_hausdorff _ hw,inter_eq_left.mpr he,
    inter_comm,show finrank ℝ V-1-finrank ℝ L = finrank ℝ Lᗮ-1 by omega,div_eq_mul_inv,div_eq_mul_inv]
  ac_rfl

end CapillaryLp.Steiner
