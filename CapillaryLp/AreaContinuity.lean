import CapillaryLp.LocalArea

/-! # Weak continuity of the classical area measures -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable [MeasurableSpace V] [BorelSpace V]
variable {B C : ℕ → Measure V}

variable {M : ℝ≥0} {b : ℕ → FiniteMeasure V}


def finiteTerm (K : ConvexBody V) (l : ℕ) : FiniteMeasure V := ⟨term K l,inferInstance⟩
def finiteArea (K : ConvexBody V) (k : ℕ) : FiniteMeasure V := ⟨areaMeasure K k,inferInstance⟩

theorem finiteTerm_eq (h : Expansion K (fun l => (b l : Measure V))) (hl : l < finrank ℝ V) :
    finiteTerm K l = b l := FiniteMeasure.toMeasure_injective ((expansion K).unique h hl)

theorem term_cont (l : ℕ) : Continuous (fun K : ConvexBody V => finiteTerm K l) := by
  by_cases hl : l < finrank ℝ V
  · rw [continuous_iff_continuousAt]
    intro K
    rw [ContinuousAt,tendsto_def]
    intro U hU
    let T := box V ((finiteTube K 1).mass + 1) ∩ {b | b l ∈ (interior U)ᶜ}
    have hc : IsCompact T := (box_compact _).inter_right
      (isOpen_interior.isClosed_compl.preimage (continuous_apply l))
    have hh := projected_closed hc
    have hk : K ∈ {P : ConvexBody V | ∃ b ∈ T, Expansion P (fun l => (b l : Measure V))}ᶜ := by
      rintro ⟨b,hb,he⟩
      exact hb.2 (finiteTerm_eq he hl ▸ mem_interior_iff_mem_nhds.mpr hU)
    filter_upwards [hh.isOpen_compl.mem_nhds hk,mass_near K] with P hp hm
    obtain ⟨b,hb,he⟩ := (expansion P).box_exists hm
    change finiteTerm P l ∈ U
    rw [finiteTerm_eq he hl]
    apply interior_subset
    by_contra ht
    exact hp ⟨b,⟨hb,ht⟩,he⟩
  have he : (fun K : ConvexBody V => finiteTerm K l) = fun _ => 0 := by
    funext K
    apply FiniteMeasure.toMeasure_injective
    simp [finiteTerm,term,hl]
  rw [he]
  exact continuous_const

theorem area_cont (k : ℕ) : Continuous (fun K : ConvexBody V => finiteArea K k) := by
  by_cases hk : k < finrank ℝ V
  · let c : ℝ≥0∞ := ((finrank ℝ V - 1).choose k : ℝ≥0∞)⁻¹
    have he : (fun K : ConvexBody V => finiteArea K k) =
        fun K => c.toNNReal • finiteTerm K (finrank ℝ V - 1 - k) := by
      funext K
      apply FiniteMeasure.toMeasure_injective
      change areaMeasure K k = (↑c.toNNReal : ℝ≥0∞) • term K _
      rw [areaMeasure,ite_eq_left hk,ENNReal.coe_toNNReal (show c ≠ ∞ from inv_choose_finite hk)]
    rw [he]
    exact (continuous_const (y:=c.toNNReal)).smul (term_cont (V:=V) (finrank ℝ V - 1 - k))
  have he : (fun K : ConvexBody V => finiteArea K k) = fun _ => 0 := by
    funext K
    apply FiniteMeasure.toMeasure_injective
    simp [finiteArea,areaMeasure,hk]
  rw [he]
  exact continuous_const

end CapillaryLp.Steiner
