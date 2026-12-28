import CapillaryLp.BeltMeasure
import CapillaryLp.LiftingFormula

/-! # The area of a belt in a proper subspace -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}

open Real

variable {a b θ : ℝ} {U : Set L} {D : Set Lᗮ} {I : Set ℝ}

variable [MeasurableSpace V] [BorelSpace V]


theorem angleMass_pos (hi : Ioo a b ⊆ angles) (hab : a < b) (j e : ℕ) :
    0 < angleMass j e (Ioo a b) := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have he := (lintegral_eq_zero_iff (density_meas j e)).mp hz
  have hs : volume (Ioo a b) ≠ 0 := isOpen_Ioo.measure_ne_zero _ (nonempty_Ioo.mpr hab)
  let _ : NeZero (volume.restrict (Ioo a b)) := ⟨by simpa using hs⟩
  obtain ⟨β,hβ,h⟩ := (ae_restrict_mem (μ:=volume) measurableSet_Ioo |>.and he).exists
  exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos (angles_sin (hi hβ)) j)
    (pow_pos (angles_cos (hi hβ)) e))).ne' h

theorem belt_area (H : ConvexBody L) (hl : finrank ℝ L < finrank ℝ V) (hk : k < finrank ℝ L)
    (hu : U ⊆ sphere 0 1) (hd : D ⊆ sphere 0 1) (hi : I ⊆ angles)
    (hu' : MeasurableSet U) (hd' : MeasurableSet D) (hi' : MeasurableSet I) :
    areaMeasure (ambient H) k (belt L U D I) =
      ratio (finrank ℝ V) (finrank ℝ L) k * μHE[finrank ℝ Lᗮ-1] D *
        areaMeasure H k U * angleMass (finrank ℝ L-1-k) (finrank ℝ Lᗮ-1) I := by
  rw [lift_area H hl hk,smul_apply,smul_eq_mul,
    belt_lifting hu hd hi hu' hd' hi' _ _ _ (area_ae H k),angular_hausdorff,
    Measure.restrict_apply hd',inter_eq_left.mpr hd]
  ring

theorem ratio_pos (hk : k < m) : 0 < ratio d m k :=
  ENNReal.div_pos (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
    (ENNReal.natCast_ne_top _)

/-- Lemma 3.6 for measurable subsets of the two unit spheres. -/
theorem lemma_3_6 (H : ConvexBody L) (hl : finrank ℝ L < finrank ℝ V) (hk : k < finrank ℝ L)
    (hu : U ⊆ sphere 0 1) (hd : D ⊆ sphere 0 1)
    (hu' : MeasurableSet U) (hd' : MeasurableSet D)
    (hu₀ : 0 < areaMeasure H k U) (hd₀ : 0 < μHE[finrank ℝ Lᗮ-1] D)
    (ha : 0 < a) (hab : a < b) (hb : b < π/2) :
    areaMeasure (ambient H) k (belt L U D (Ioo a b)) =
      ratio (finrank ℝ V) (finrank ℝ L) k * μHE[finrank ℝ Lᗮ-1] D * areaMeasure H k U *
        ∫⁻ β in Ioo a b, ENNReal.ofReal
          (sin β ^ (finrank ℝ L-k-1) * cos β ^ (finrank ℝ V-1-finrank ℝ L)) ∧
    0 < areaMeasure (ambient H) k (belt L U D (Ioo a b)) := by
  have hi : Ioo a b ⊆ angles := Ioo_subset_Ioo ha.le hb.le
  have he := L.finrank_add_finrank_orthogonal
  rw [belt_area H hl hk hu hd hi hu' hd' measurableSet_Ioo,
    show finrank ℝ L-k-1 = finrank ℝ L-1-k by omega,
    show finrank ℝ V-1-finrank ℝ L = finrank ℝ Lᗮ-1 by omega]
  have mul {x y : ℝ≥0∞} (hx : 0 < x) (hy : 0 < y) : 0 < x*y :=
    ENNReal.mul_pos hx.ne' hy.ne'
  exact ⟨rfl,mul (mul (mul (ratio_pos hk) hd₀) hu₀) (angleMass_pos hi hab _ _)⟩

end CapillaryLp.Steiner
