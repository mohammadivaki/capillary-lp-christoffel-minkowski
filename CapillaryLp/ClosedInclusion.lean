import CapillaryLp.ClosedNorm

/-! # The restriction to lower order and the equivalence of Hölder norms -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

namespace HolderModel

variable {B : ℝ≥0} {M : HolderModel n R α m ℝ} {N : HolderModel n R α j ℝ}

variable (M N)

theorem lowerMap (hr : RangeCondition R α) (h : j ≤ m) :
    ∃ L : M.Even →L[ℝ] N.Even, ∀ z, EqOn (N.function (L z)) (M.function z) (disk n R) := by
  have he (z : M.Even) (w : N.Even) :
      (∀ i, M.atPoint i z = N.atPoint i w) ↔ EqOn (N.function w) (M.function z) (disk n R) := by
    simp only [atPoint_apply]
    exact ⟨fun h x hx => (h ⟨x,hx⟩).symm,fun h i => (h i.2).symm⟩
  have hh (z : M.Even) : ∃! w, ∀ i, M.atPoint i z = N.atPoint i w := by
    obtain ⟨w,hw⟩ := N.of_even hr.low ((M.function_reg z).of_le h) (M.parity z)
    exact ⟨w,(he z w).mpr hw,fun v hv => N.ext_even hr.pos (((he z v).mp hv).trans hw.symm)⟩
  obtain ⟨L,hL⟩ := relation_map M.atPoint N.atPoint hh
  exact ⟨L,fun z => (he z _).mp (hL z)⟩

theorem norm_bound (hr : RangeCondition R α) (B : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : M.Even, DerivativeBounds R α B m (M.function z) → ‖z‖ < C := by
  let A := build n R α m ℝ
  obtain ⟨L,hL⟩ := A.lowerMap M hr le_rfl
  refine ⟨‖L‖*(B+B) + 1,by positivity,fun z hz => ?_⟩
  obtain ⟨v,hv⟩ := A.of_even hr.low (M.function_reg z) (M.parity z)
  have he := M.ext_even hr.pos ((hL v).trans hv)
  have hb : ‖v‖ ≤ (B:ℝ) + B := build_norm hr.pos v.val hv hz
  rw [← he]
  exact ((L.le_opNorm v).trans (mul_le_mul_of_nonneg_left hb (norm_nonneg L))).trans_lt
    (lt_add_one _)

end HolderModel

end CapillaryLp.DiskSpace

