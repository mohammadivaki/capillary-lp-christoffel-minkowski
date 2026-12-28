import CapillaryLp.LocalPolynomial

/-! # The classical area measures of a compact convex set -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable [MeasurableSpace V] [BorelSpace V]
variable {B C : ℕ → Measure V}


def term (K : ConvexBody V) (l : ℕ) : Measure V :=
  if l < finrank ℝ V then (exists_expansion K).choose l else 0

theorem expansion (K : ConvexBody V) : Expansion K (term K) := by
  intro r hr
  rw [(exists_expansion K).choose_spec r hr]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [term,ite_eq_left (Finset.mem_range.mp hl)]

instance (K : ConvexBody V) (l : ℕ) : IsFiniteMeasure (term K l) := by
  by_cases hl : l < finrank ℝ V
  · exact (expansion K).finite hl
  simp [term,hl]
  infer_instance

/-- S_k(K,·), with Schneider's binomial normalization, as a measure on the ambient space. -/
def areaMeasure (K : ConvexBody V) (k : ℕ) : Measure V :=
  if k < finrank ℝ V then
    (((finrank ℝ V - 1).choose k : ℝ≥0∞)⁻¹) • term K (finrank ℝ V - 1 - k)
  else 0

theorem inv_choose_finite (hk : k < d) : ((d-1).choose k : ℝ≥0∞)⁻¹ ≠ ∞ :=
  ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos (show k ≤ d-1 by omega)).ne')

instance (K : ConvexBody V) (k : ℕ) : IsFiniteMeasure (areaMeasure K k) := by
  by_cases hk : k < finrank ℝ V
  · constructor
    rw [areaMeasure,ite_eq_left hk,smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (inv_choose_finite hk)) (measure_lt_top _ _)
  rw [areaMeasure,ite_eq_right hk]
  infer_instance

theorem area_apply (K : ConvexBody V) (hk : k < finrank ℝ V) (W : Set V) :
    areaMeasure K k W = term K (finrank ℝ V - 1 - k) W / (finrank ℝ V - 1).choose k := by
  rw [areaMeasure,ite_eq_left hk,smul_apply,smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem term_eq (K : ConvexBody V) (h : k + l + 1 = finrank ℝ V) :
    term K l = ((finrank ℝ V - 1).choose k : ℝ≥0∞) • areaMeasure K k := by
  have hk : k < finrank ℝ V := by omega
  rw [areaMeasure,ite_eq_left hk,show finrank ℝ V - 1 - k = l by omega,smul_smul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
      (ENNReal.natCast_ne_top _),one_smul]

theorem area_concentrated (K : ConvexBody V) (k : ℕ) :
    areaMeasure K k (sphere 0 1)ᶜ = 0 := by
  by_cases hk : k < finrank ℝ V
  · rw [area_apply K hk,(expansion K).concentrated (by omega),ENNReal.zero_div]
  rw [areaMeasure,ite_eq_right hk]
  rfl

theorem area_support (K : ConvexBody V) (k : ℕ) :
    (areaMeasure K k).support ⊆ sphere 0 1 :=
  Measure.support_subset_of_isClosed isClosed_sphere (ae_iff.mpr (area_concentrated _ _))

theorem area_ae (K : ConvexBody V) (k : ℕ) : ∀ᵐ u ∂areaMeasure K k, ‖u‖ = 1 :=
  (show ∀ᵐ u ∂areaMeasure K k, u ∈ sphere (0:V) 1 from ae_iff.mpr (area_concentrated K k)).mono
    fun _ hu => mem_sphere_zero_iff_norm.mp hu

end CapillaryLp.Steiner
