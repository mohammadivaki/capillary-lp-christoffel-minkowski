import CapillaryLp.AmbientExpansion
import CapillaryLp.SphericalMeasure

/-! # The subspace formula for area measures -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}
variable [MeasurableSpace V] [BorelSpace V] {f : V → ℝ≥0∞}

open Real


theorem lifting_smul (L : Submodule ℝ V) (j e : ℕ) (μ : Measure L) (c : ℝ≥0∞) :
    lifting L j e (c • μ) = c • lifting L j e μ := by
  ext W hw
  rw [lifting_apply L _ _ _ hw,smul_apply,lifting_apply L _ _ _ hw,lintegral_smul_measure]

def ratio (d m k : ℕ) : ℝ≥0∞ := ((m-1).choose k : ℝ≥0∞) / (d-1).choose k

theorem lift_area (H : ConvexBody L) (hl : finrank ℝ L < finrank ℝ V) (hk : k < finrank ℝ L) :
    areaMeasure (ambient H) k = ratio (finrank ℝ V) (finrank ℝ L) k •
      lifting L (finrank ℝ L-1-k) (finrank ℝ Lᗮ-1) (areaMeasure H k) := by
  have hd := L.finrank_add_finrank_orthogonal
  let e := finrank ℝ Lᗮ - 1
  have he : finrank ℝ Lᗮ = e+1 := by unfold e; omega
  have hi : finrank ℝ V - 1 - k = e+1+(finrank ℝ L-1-k) := by omega
  rw [areaMeasure,ite_eq_left (hk.trans hl),ambient_term H he (by omega),hi,
    embedded_lower,term_eq H (k:=k) (by omega),lifting_smul,smul_smul,ratio,div_eq_mul_inv,mul_comm]

theorem lift_integral (H : ConvexBody L) (hl : finrank ℝ L < finrank ℝ V)
    (hk : k < finrank ℝ L) (hf : Measurable f) :
    ∫⁻ v, f v ∂areaMeasure (ambient H) k =
      ratio (finrank ℝ V) (finrank ℝ L) k *
        ∫⁻ ξ, averaged L (finrank ℝ L-1-k) (finrank ℝ Lᗮ-1) f ξ ∂areaMeasure H k := by
  rw [lift_area H hl hk,lintegral_smul_measure,lifting_integral _ _ _ _ hf,smul_eq_mul]

/-- Theorem 3.5. The formula holds also for k = 0 and bodies of empty relative interior. -/
theorem theorem_3_5 (H : ConvexBody L) (hl : finrank ℝ L < finrank ℝ V)
    (hk : k < finrank ℝ L) (hf : Measurable f) :
    ∫⁻ v, f v ∂areaMeasure (ambient H) k =
      (((finrank ℝ L-1).choose k : ℝ≥0∞) / (finrank ℝ V-1).choose k) *
        ∫⁻ ξ : L, ∫⁻ η in sphere (0 : Lᗮ) 1, ∫⁻ β in Ioo 0 (π/2),
          ENNReal.ofReal (sin β ^ (finrank ℝ L - k - 1) * cos β ^ (finrank ℝ V - 1 - finrank ℝ L)) *
          f (sin β • (ξ:V) + cos β • (η:V))
            ∂volume ∂μHE[finrank ℝ Lᗮ-1] ∂areaMeasure H k := by
  have hd := L.finrank_add_finrank_orthogonal
  rw [lift_integral H hl hk hf]
  unfold averaged density
  rw [angular_hausdorff,show finrank ℝ V - 1 - finrank ℝ L = finrank ℝ Lᗮ - 1 by omega,
    show finrank ℝ L - k - 1 = finrank ℝ L - 1 - k by omega]
  rfl

end CapillaryLp.Steiner
