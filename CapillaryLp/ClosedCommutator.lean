import CapillaryLp.TangentHolder
import CapillaryLp.FieldBounds

/-! # The right-hand side after one differentiation -/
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


theorem comm_reg (hr : RangeCondition R α) (hV : Smooth R V)
    (hu : ∀ x ∈ disk n R, ContDiffAt ℝ 3 u x) (hf : Regular R α 3 u) :
    Regular R α 1 (fun x => D2 (fun y => fderiv ℝ u y (V y)) x - D3 u x (V x)) := by
  have hc : C2 R u := fun _ hx => cd3_to2 (hu _ hx)
  have hg := (hf.grad hr.pos hc).down
  have hh := hf.hess hr.pos hc
  apply Regular.clm hr.high.le
  intro a
  apply Regular.clm hr.high.le
  intro b
  have ha := regular_smooth hr.high.le (smooth_d hV) 1
  have hb := regular_smooth hr.high.le (smooth_d (smooth_d hV)) 1
  refine ((((hh.eval a).ap (ha.eval b) hr.low).add ((hh.eval b).ap (ha.eval a) hr.low)).add
    (hg.ap ((hb.eval a).eval b) hr.low)).congr ?_
  intro x hx
  change _ = D2 (fun y => fderiv ℝ u y (V y)) x a b - D3 u x (V x) a b
  rw [D2_field (hu _ hx) ((hV _ hx).of_le (by simp)),add_sub_cancel_left]

theorem field_reg {F : E n → X} (hr : RangeCondition R α) (hV : Smooth R V)
    (h : Smooth R F) : Regular R α 1 (fun x => fderiv ℝ F x (V x)) :=
  regular_smooth hr.high.le (fun _ hx => (smooth_d h _ hx).clm_apply (hV _ hx)) 1

theorem trace_reg (hr : RangeCondition R α) (hs : Smooth R A) (hV : Smooth R V)
    (hu : ∀ x ∈ disk n R, ContDiffAt ℝ 3 u x) (hf : Regular R α 3 u)
    (hg : Regular R α 2 (linearOp A u)) :
    Regular R α 1 (linearOp A (fun x => fderiv ℝ u x (V x))) := by
  have hc : C2 R u := fun _ hx => cd3_to2 (hu _ hx)
  have hh (x) (hx : x ∈ disk n R) := (cd3_Hess (hu x hx)).differentiableAt (by simp)
  have hd (x) (hx : x ∈ disk n R) := (hs x hx).differentiableAt (by simp)
  have h₁ := (hg.diff hr.pos (fun x hx => (hd x hx).clm_apply (hh x hx))).ap
    (regular_smooth hr.high.le hV 1) hr.low
  have h₂ := Regular.ap (X:=Mat n) (Y:=ℝ) (field_reg hr hV hs)
    (((hf.hess hr.pos hc).linear (matOf n)).congr (f':=Hess u) (fun _ _ => matOf_Hess u _)) hr.low
  have h₃ := Regular.ap (X:=Mat n) (Y:=ℝ) (regular_smooth hr.high.le hs 1)
    ((comm_reg hr hV hu hf).linear (matOf n)) hr.low
  refine ((h₁.sub h₂).add h₃).congr ?_
  intro x hx
  simp only [linearOp]
  have he : fderiv ℝ (linearOp A u) x (V x) =
      A x (matOf n (D3 u x (V x))) + (fderiv ℝ A x (V x)) (Hess u x) := by
    refine (congrArg (fun L : E n →L[ℝ] ℝ => L (V x)) (fderiv_clm_apply (hd x hx) (hh x hx))).trans ?_
    exact congrArg (fun M => A x M + (fderiv ℝ A x (V x)) (Hess u x)) (D_Hess (hu _ hx) (V x))
  rw [he]
  have aux (L : DualMat n) (Z : Bil n) (w : E n → ℝ) (r : ℝ) :
      L (matOf n Z) + r - r + L (matOf n (D2 w x - Z)) = L (Hess w x) := by
    rw [map_sub,map_sub,matOf_Hess]
    ring
  exact aux (A x) (D3 u x (V x)) _ (fderiv ℝ A x (V x) (Hess u x))


end CapillaryLp.DiskSpace

