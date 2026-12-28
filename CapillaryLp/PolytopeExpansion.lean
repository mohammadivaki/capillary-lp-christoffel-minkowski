import CapillaryLp.FacePrism

/-! # The polynomial formula for a polytope of arbitrary dimension -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

open Convex

variable {p : V} {G : Set V}
variable [MeasurableSpace V] [BorelSpace V]


def polyCoeff (hP : IsPolytope (P : Set V)) (l : ℕ) : Measure V :=
  ∑ F ∈ (faces hP).filter (fun F => dim F + l + 1 = finrank ℝ V), contribution P F

theorem polyCoeff_apply (hP : IsPolytope (P : Set V)) (l : ℕ) (hW : MeasurableSet W) :
    polyCoeff hP l W =
      ∑ F ∈ (faces hP).filter (fun F => dim F + l + 1 = finrank ℝ V),
        μHE[dim F] F * surface (Dir F)ᗮ (normalCone (P : Set V) F ∩ W) := by
  rw [polyCoeff,sum_apply]
  exact Finset.sum_congr rfl fun F _ => contribution_apply P F hW

theorem poly_expansion (hP : IsPolytope (P : Set V)) : Expansion P (polyCoeff hP) := by
  intro r hr
  rw [tube_pieces hP hr]
  simp only [polyCoeff,Finset.sum_filter,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  have he : dim F + finrank ℝ (Dir F)ᗮ = finrank ℝ V :=
    (Dir F).finrank_add_finrank_orthogonal
  by_cases hh : dim F = finrank ℝ V
  · simp [contribution_top P hh]
  have hi : finrank ℝ (Dir F)ᗮ - 1 ∈ Finset.range (finrank ℝ V) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem _ hi,ite_eq_left (by omega)]
  intro j _ hj
  rw [ite_eq_right (by omega),smul_zero]

end CapillaryLp.Steiner
