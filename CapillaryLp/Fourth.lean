import CapillaryLp.ClosedCommutator
import CapillaryLp.ClosedRecovery

/-! # Third and fourth derivatives up to the boundary -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open Matrix HolderModel
open scoped Matrix.Norms.Elementwise

variable {A : E n → DualMat n} {B : E n → ℝ} {k : ℕ}

variable {V : E n → E n}


theorem linear_three (hr : RangeCondition R α) (hn : 0 < n) (ha : PrincipalPart R α A)
    (hs : Smooth R A) (hu : C2 R u) (hb : Robin R u) (hf : Regular R α 2 u)
    (hg : Regular R α 1 (linearOp A u)) : Regular R α 3 u :=
  linear_up hr ha hs hu hf (direction_reg hr hn ha hs hu hb hf hg) hg

theorem linear_four_aux (hr : RangeCondition R α) (hn : 0 < n) (ha : PrincipalPart R α A)
    (hs : Smooth R A) (hu : ∀ x ∈ disk n R, ContDiffAt ℝ 3 u x)
    (hb : Robin R u) (hf : Regular R α 3 u) (hg : Regular R α 2 (linearOp A u)) :
    Regular R α 4 u := by
  have hc : C2 R u := fun _ hx => cd3_to2 (hu _ hx)
  apply linear_up hr ha hs hc hf _ hg
  intro a
  have hv := dir_tangent R a
  have ht := direction_reg hr hn ha hs hc hb hf.down hg.down a
  refine linear_three hr hn ha hs ?_ (hv.robin hr.pos hc hb) ht (trace_reg hr hs hv.reg hu hf hg)
  intro x hx
  exact ((hu x hx).fderiv_right (m:=2) (by norm_num)).clm_apply ((hv.reg _ hx).of_le (by simp))

theorem linear_four (hr : RangeCondition R α) (hn : 0 < n) (ha : PrincipalPart R α A)
    (hs : Smooth R A) (hu : C2 R u) (hb : Robin R u) (hf : Regular R α 2 u)
    (hg : Regular R α 2 (linearOp A u)) : Regular R α 4 u := by
  have h₃ := linear_three hr hn ha hs hu hb hf hg.down
  obtain ⟨v,hv,he,hv'⟩ := h₃.extension hr.pos hr.low
  have hv₃ : ∀ x ∈ disk n R, ContDiffAt ℝ 3 v x := fun _ _ => by simpa using hv.contDiffAt
  have hv₂ : C2 R v := fun _ hx => cd3_to2 (hv₃ _ hx)
  have he' : EqOn (linearOp A u) (linearOp A v) (disk n R) :=
    fun _ hx => congrArg (A _) (disk_Hess_eq hr.pos hu hv₂ he.symm hx)
  have hr' : Robin R v := by
    intro x hx
    have hm := mem_disk.mpr hx.le
    rw [disk_deriv_eq hr.pos hm (hv₂.diff hm) (hu.diff hm) he,he hm,hb x hx]
  exact (linear_four_aux hr hn ha hs hv₃ hr' hv' (hg.congr he')).congr he


end CapillaryLp.DiskSpace

