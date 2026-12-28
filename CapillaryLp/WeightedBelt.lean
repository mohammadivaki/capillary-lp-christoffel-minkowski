import CapillaryLp.AreaLimit

/-! # The weighted area integrals on belts in Theorem 3.11 -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {K : ConvexBody V} {u : V} {k : ℕ} {W : Set V}
    {A : ℕ → ConvexBody V} {Q : ℕ → ℝ} {M p c θ : ℝ} {l H : ℝ≥0∞}

def weightedArea (A : ℕ → ConvexBody V) (k : ℕ) (Q : ℕ → ℝ) (W : Set V) (i : ℕ) :=
  ∫⁻ v in W, ENNReal.ofReal ((A i).innerSupportFun v ^ (1-Q i)) ∂areaMeasure (A i) k

/-- Here the two bounds for the prescribed function include the reciprocal
of the binomial coefficient in the density of the classical area measure. -/
structure CapBounds (A : ℕ → ConvexBody V) (k : ℕ) (u : V) (θ : ℝ)
    (Q : ℕ → ℝ) (M p : ℝ) (l H : ℝ≥0∞) : Prop where
  lower : 0 < l
  upper : H ≠ ⊤
  one_le : 1 ≤ M
  powers : ∀ i, Q i ∈ Icc 1 p
  support : ∀ i v, v ∈ roundCap u θ → (A i).innerSupportFun v ≤ M
  prescribed : ∀ i W, W ⊆ roundCap u θ → MeasurableSet W →
    l * angular V W ≤ weightedArea A k Q W i ∧ weightedArea A k Q W i ≤ H * angular V W

theorem CapBounds.weights (h : CapBounds A k u θ Q M p l H)
    (hs : closure W ⊆ roundCap u θ) (hc : 0 < c) (hc' : c < 1)
    (he : ∀ᶠ i in atTop, ∀ v ∈ closure W, c ≤ (A i).innerSupportFun v) :
    ∀ᶠ i in atTop, ∀ v ∈ closure W,
      M^(1-p) ≤ (A i).innerSupportFun v ^ (1-Q i) ∧
        (A i).innerSupportFun v ^ (1-Q i) ≤ c^(1-p) := by
  filter_upwards [he] with i hi v hv
  obtain ⟨hq,hp⟩ := h.powers i
  have hn := sub_nonpos.mpr hq
  have hp' := sub_le_sub_left hp 1
  exact ⟨(Real.rpow_le_rpow_of_exponent_le h.one_le hp').trans
      (Real.rpow_le_rpow_of_nonpos (hc.trans_le (hi v hv)) (h.support i v (hs hv)) hn),
    (Real.rpow_le_rpow_of_nonpos hc (hi v hv) hn).trans
      (Real.rpow_le_rpow_of_exponent_ge hc hc'.le hp')⟩

theorem CapBounds.integrals (h : CapBounds A k u θ Q M p l H)
    (hs : closure W ⊆ roundCap u θ) (hw : MeasurableSet W) (hc : 0 < c) (hc' : c < 1)
    (he : ∀ᶠ i in atTop, ∀ v ∈ closure W, c ≤ (A i).innerSupportFun v) :
    ∀ᶠ i in atTop,
      ENNReal.ofReal (M^(1-p)) * areaMeasure (A i) k W ≤ weightedArea A k Q W i ∧
      weightedArea A k Q W i ≤ ENNReal.ofReal (c^(1-p)) * areaMeasure (A i) k W := by
  filter_upwards [h.weights hs hc hc' he] with i hi
  rw [weightedArea,← setLIntegral_const,← setLIntegral_const]
  exact ⟨setLIntegral_mono' hw fun v hv =>
      ENNReal.ofReal_le_ofReal (hi v (subset_closure hv)).1,
    setLIntegral_mono' hw fun v hv =>
      ENNReal.ofReal_le_ofReal (hi v (subset_closure hv)).2⟩

theorem CapBounds.exclude_zero (h : CapBounds A k u θ Q M p l H)
    (hA : Tendsto A atTop (𝓝 K)) (hs : closure W ⊆ roundCap u θ)
    (ho : openSphere W) (hw : W.Nonempty) (hc : 0 < c) (hc' : c < 1)
    (he : ∀ᶠ i in atTop, ∀ v ∈ closure W, c ≤ (A i).innerSupportFun v)
    (hz : areaMeasure K k (closure W) = 0) : False := by
  have hu : W ⊆ sphere 0 1 := fun _ hv => (hs (subset_closure hv)).1
  have hm := openSphere_meas hu ho
  obtain ⟨h₁,h₂⟩ := area_limsup_closed (k:=k) hA W
  have ht : Tendsto (fun i => areaMeasure (A i) k W) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le bot_le
      (h₁.trans (h₂.trans_eq hz))
  have hm' := ENNReal.Tendsto.const_mul ht (a:=ENNReal.ofReal (c^(1-p)))
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at hm'
  have hz' : Tendsto (weightedArea A k Q W) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm'
      (Eventually.of_forall fun _ => bot_le) ((h.integrals hs hm hc hc' he).mono fun _ hi => hi.2)
  have hp := ENNReal.mul_pos h.lower.ne' (openSphere_pos hu ho hw).ne'
  exact hp.not_ge (ge_of_tendsto hz' (Eventually.of_forall fun i =>
    (h.prescribed i W (subset_closure.trans hs) hm).1))

theorem CapBounds.limit (h : CapBounds A k u θ Q M p l H)
    (hA : Tendsto A atTop (𝓝 K)) (hs : closure W ⊆ roundCap u θ)
    (ho : openSphere W) (hc : 0 < c) (hc' : c < 1)
    (he : ∀ᶠ i in atTop, ∀ v ∈ closure W, c ≤ (A i).innerSupportFun v) :
    areaMeasure K k W ≤ (ENNReal.ofReal (M^(1-p)))⁻¹ * H * angular V W := by
  have hu : W ⊆ sphere 0 1 := fun _ hv => (hs (subset_closure hv)).1
  have hm := openSphere_meas hu ho
  let t := ENNReal.ofReal (M^(1-p))
  have ht : t ≠ 0 := (ENNReal.ofReal_pos.mpr
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le h.one_le) _)).ne'
  have hl : t * areaMeasure K k W ≤ liminf (weightedArea A k Q W) atTop := by
    refine le_trans (mul_le_mul_right (area_liminf_open hA hu ho) t) ?_
    rw [← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
    exact liminf_le_liminf ((h.integrals hs hm hc hc' he).mono fun _ hi => hi.1)
  have hh : limsup (weightedArea A k Q W) atTop ≤ H * angular V W :=
    limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun i =>
      (h.prescribed i W (subset_closure.trans hs) hm).2)
  have hw := mul_le_mul_right (hl.trans (le_trans liminf_le_limsup hh)) t⁻¹
  rw [← mul_assoc,ENNReal.inv_mul_cancel ht ENNReal.ofReal_ne_top,one_mul,← mul_assoc] at hw
  exact hw

end CapillaryLp.Steiner
