import CapillaryLp.SmallBelt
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

/-- The area measures are bounded above on the cap. A positive support bound on a
subset of the cap implies a positive lower bound for the density on that subset. -/
structure CapBounds (A : ℕ → ConvexBody V) (k : ℕ) (u : V) (θ : ℝ) : Prop where
  upper : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ i W, W ⊆ roundCap u θ → MeasurableSet W →
    areaMeasure (A i) k W ≤ C * angular V W
  lower : ∀ c : ℝ, 0 < c → ∃ d : ℝ≥0∞, 0 < d ∧ ∀ i W, W ⊆ roundCap u θ → MeasurableSet W →
    (∀ v ∈ W, c ≤ (A i).innerSupportFun v) → d * angular V W ≤ areaMeasure (A i) k W

theorem CapBounds.positive (h : CapBounds A k u θ) (hA : Tendsto A atTop (𝓝 K))
    (hW : IsClosed W) (hs : W ⊆ roundCap u θ) (hp : 0 < angular V W)
    {c : ℝ} (hc : 0 < c) (he : ∀ᶠ i in atTop, ∀ v ∈ W, c ≤ (A i).innerSupportFun v) :
    0 < areaMeasure K k W := by
  obtain ⟨d,hd,hh⟩ := h.lower c hc
  refine lt_of_lt_of_le (ENNReal.mul_pos hd.ne' hp.ne') (area_limit_closed hA hW ?_)
  exact he.mono (fun i hi => hh i W hs hW.measurableSet hi)

theorem CapBounds.limit (h : CapBounds A k u θ) (hA : Tendsto A atTop (𝓝 K)) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ W, W ⊆ roundCap u θ → openSphere W →
      areaMeasure K k W ≤ C * angular V W := by
  obtain ⟨C,hC,hh⟩ := h.upper
  refine ⟨C,hC,fun W hs ho => ?_⟩
  have hw : W ⊆ sphere 0 1 := fun _ h => (hs h).1
  exact area_limit_relative hA hw ho
    (Eventually.of_forall fun i => hh i W hs (openSphere_meas hw ho))

theorem no_horizontal_limit (h : CapBounds A k (z:V) θ) (hA : Tendsto A atTop (𝓝 K))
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
  have hu := belt_unit L z δ a b
  have hp := openSphere_pos (subset_closure.trans hu) ho (belt_nonempty hm hzδ hab)
  have hc' := mul_pos hc (angles_sin (show a ∈ angles from ⟨ha₀,hab.trans (hb'.trans hθ.2)⟩))
  have hw := h.positive hA isClosed_closure hs' (lt_of_lt_of_le hp (measure_mono subset_closure))
    hc' (eventually_atTop.mpr ⟨i₀,hi⟩)
  have hm' : k ≤ finrank ℝ L := by
    by_contra! hlt
    rw [hl] at hlt
    rw [lemma_3_7 K hlt,FunLike.coe_zero,Pi.zero_apply] at hw
    exact lt_irrefl _ hw
  rcases hm'.lt_or_eq with hr|hr
  · rw [← hH] at hw
    have hp' := subspace_area_pos hd hr isClosed_closure.measurableSet hw
    obtain ⟨C,hC,hbnd⟩ := h.limit hA
    have hg := ENNReal.mul_pos (ratio_pos (d:=finrank ℝ V) hr).ne' hp'.ne'
    apply hg.not_ge
    apply belt_limits hk hθ.1 (ENNReal.mul_ne_top hC (measure_ne_top (angular L) (sphere 0 1)))
    intro a b ha₀ hab hb'
    obtain ⟨δ,_,hzδ,_,ho,_,hs',_⟩ := he a b ha₀ hab hb'
    have ht := hbnd _ (subset_closure.trans hs') ho
    rw [← hH] at ht
    exact belt_compare hd hr hzδ (Ioo_subset_Ioo ha₀.le (hb'.trans hθ.2).le)
      hab (hb'.trans hθ.2) ht
  · rw [hr] at hw
    have ht := top_support_by_polytopes (symmetric_limit hA ha) hl hd
    exact hw.ne' (measure_mono_null (ha'.subset_compl_right.trans
      (compl_subset_compl.mpr ht)) Measure.measure_compl_support)

end CapillaryLp.Steiner
