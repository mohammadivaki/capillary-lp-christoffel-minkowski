import CapillaryLp.SmallBelt
import CapillaryLp.WeightedBelt
import CapillaryLp.SubspaceApproximation

/-! # The obstruction to a horizontal Hausdorff limit -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}

open Real

variable {a b θ : ℝ} {U : Set L} {D : Set Lᗮ} {I : Set ℝ}

variable [MeasurableSpace V] [BorelSpace V] {A : ℕ → ConvexBody V} {z : Lᗮ} {δ : ℝ} {C : ℝ≥0∞}

variable {Q : ℕ → ℝ} {M p : ℝ} {d₀ d₁ : ℝ≥0∞}

theorem no_horizontal_limit (h : CapBounds A k (z:V) θ Q M p d₀ d₁)
    (hA : Tendsto A atTop (𝓝 K))
    (ha : ∀ i, symmetric (A i)) (hk : 0 < k) (hθ : θ ∈ angles)
    (hl : L = Submodule.span ℝ (K : Set V)) (hz : ‖z‖ = 1) (hm : 0 < finrank ℝ L) :
    False := by
  have hd : finrank ℝ L < finrank ℝ V := by
    have hh := L.finrank_add_finrank_orthogonal
    have hn : Nontrivial Lᗮ := ⟨⟨z,0,by intro h; simp [h] at hz⟩⟩
    have : 0 < finrank ℝ Lᗮ := finrank_pos_iff.mpr hn
    omega
  have hs : (K : Set V) ⊆ L := by rw [hl]; exact Submodule.subset_span
  obtain ⟨H,hH⟩ := subspace_rep hs
  obtain ⟨c,hc,he⟩ := lemma_3_10 hA ha hl hz hθ.2
  obtain ⟨b,hb,hb'⟩ := exists_between hθ.1
  obtain ⟨a,ha₀,hab⟩ := exists_between hb
  obtain ⟨δ,_,hzδ,_,ho,_,hs',ha',i₀,hi⟩ := he a b ha₀ hab hb'
  let c' := min c (1/2)
  have hc' : 0 < c' := lt_min hc (by norm_num)
  have hsmall {a : ℝ} (ha : a ∈ angles) : c' * sin a < 1 :=
    (mul_le_of_le_one_right hc'.le (sin_le_one a)).trans_lt
      (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
  have hsine := angles_sin (show a ∈ angles from ⟨ha₀,hab.trans (hb'.trans hθ.2)⟩)
  have hn := h.exclude_zero hA hs' ho (belt_nonempty hm hzδ hab)
    (mul_pos hc' hsine) (hsmall ⟨ha₀,hab.trans (hb'.trans hθ.2)⟩)
    (eventually_atTop.mpr ⟨i₀,fun i hi' v hv =>
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hsine.le).trans (hi i hi' v hv)⟩)
  have hm' : k ≤ finrank ℝ L := by
    by_contra! hlt
    rw [hl] at hlt
    apply hn
    rw [lemma_3_7 K hlt,FunLike.coe_zero,Pi.zero_apply]
  rcases hm'.lt_or_eq with hr|hr
  · have hh := interior_in_span (symmetric_limit hA ha) hl hH
    have hp' := area_pos_of_interior hh hr
    let C := (ENNReal.ofReal (M^(1-p)))⁻¹ * d₁
    have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le h.one_le) _)).ne') h.upper
    have hg := ENNReal.mul_pos (ratio_pos (d:=finrank ℝ V) hr).ne' hp'.ne'
    apply hg.not_ge
    apply belt_limits (m:=finrank ℝ L-1) (e:=finrank ℝ Lᗮ-1) hk (by omega) hθ
      (ENNReal.mul_ne_top hC (measure_ne_top (angular L) (sphere 0 1)))
    intro a b ha₀ hab hb'
    obtain ⟨δ,_,hzδ,_,ho,_,hs',_,i₀,hi⟩ := he a b ha₀ hab hb'
    have hsa : a ∈ angles := ⟨ha₀,hab.trans (hb'.trans hθ.2)⟩
    have ht := h.limit hA hs' ho (mul_pos hc' (angles_sin hsa)) (hsmall hsa)
      (eventually_atTop.mpr ⟨i₀,fun i hi' v hv =>
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (angles_sin hsa).le).trans (hi i hi' v hv)⟩)
    rw [← hH] at ht
    exact belt_compare hd hr hzδ (Ioo_subset_Ioo ha₀.le (hb'.trans hθ.2).le) hab ht
  · rw [hr] at hn
    have ht := top_support_by_polytopes (symmetric_limit hA ha) hl hd
    exact hn (measure_mono_null (ha'.subset_compl_right.trans
      (compl_subset_compl.mpr ht)) Measure.measure_compl_support)

end CapillaryLp.Steiner
