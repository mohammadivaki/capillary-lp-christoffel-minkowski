import CapillaryLp.SubspaceSupport
import CapillaryLp.IntrinsicArea
import CapillaryLp.SupportLimit
import CapillaryLp.LiftingFormula

/-! # A positive area measure away from the orthogonal sphere -/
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

theorem rank_of_area_pos (hs : (K : Set V) ⊆ L) (hl : finrank ℝ L < finrank ℝ V)
    (hw : MeasurableSet W) (hu : W ⊆ sphere 0 1)
    (hd : Disjoint W (sphere 0 1 ∩ (Lᗮ:Set V))) (hp : 0 < areaMeasure K k W) :
    k < finrank ℝ L := by
  rcases lt_trichotomy k (finrank ℝ L) with h|rfl|h
  · exact h
  · have he : (Lᗮ : Set V) ∩ W = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hx =>
        disjoint_left.mp hd hx.2 ⟨hu hx.2,hx.1⟩
    rw [(corollary_3_9 hs hl).1 W hw hu,he,measure_empty,ENNReal.zero_div,zero_mul] at hp
    exact (lt_irrefl _ hp).elim
  · rw [area_vanish hs h,FunLike.coe_zero,Pi.zero_apply] at hp
    exact (lt_irrefl _ hp).elim

theorem subspace_area_pos (hl : finrank ℝ L < finrank ℝ V) (hk : k < finrank ℝ L)
    (hw : MeasurableSet W) (hp : 0 < areaMeasure (ambient H) k W) :
    0 < areaMeasure H k (sphere 0 1) := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have he : areaMeasure H k = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    rw [← measure_add_measure_compl isClosed_sphere.measurableSet,
      hz,area_concentrated,zero_add]
  rw [lift_area H hl hk,smul_apply,smul_eq_mul,lifting_apply _ _ _ _ hw,he,
    lintegral_zero_measure,mul_zero] at hp
  exact lt_irrefl _ hp

end CapillaryLp.Steiner
