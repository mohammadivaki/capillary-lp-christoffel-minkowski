import CapillaryLp.HolderEquiv

/-! # The linear equation and its inhomogeneous boundary condition -/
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


def linearOp (A : E n → DualMat n) (u : E n → ℝ) (x : E n) := A x (Hess u x)
def boundaryOp (B : E n → ℝ) (u : E n → ℝ) (x : E n) := B x * (fderiv ℝ u x x - u x)

structure OperatorData (R : ℝ) (A : E n → DualMat n) (B : E n → ℝ) : Prop where
  smooth : Smooth R A
  even : ∀ x ∈ disk n R, A (-x) = A x
  factor : Smooth R B
  pos : Positive R B
  parity : EvenOn R B

theorem OperatorData.linear_reg (h : OperatorData R A B) (hr : RangeCondition R α)
    (hu : C2 R u) (hf : Regular R α (m+2) u) : Regular R α m (linearOp A u) := by
  have he := (hf.hess hr.pos hu).linear (matOf n)
  exact (Regular.ap (X:=Mat n) (Y:=ℝ) (regular_smooth hr.high.le h.smooth m) he hr.low).congr
    fun _ _ => congrArg (A _) (matOf_Hess u _)

theorem OperatorData.boundary_reg (h : OperatorData R A B) (hr : RangeCondition R α)
    (hu : C2 R u) (hf : Regular R α (m+2) u) : Regular R α (m+1) (boundaryOp B u) := by
  have hx := regular_smooth (n:=n) (R:=R) (f:=id) hr.high.le (fun _ _ => contDiffAt_id) (m+1)
  exact (regular_smooth hr.high.le h.factor _).mul
    (((hf.grad hr.pos hu).ap hx hr.low).sub hf.down) hr.low

theorem OperatorData.linear_even (h : OperatorData R A B) (hR : 0 < R)
    (hu : C2 R u) (he : EvenOn R u) : EvenOn R (linearOp A u) := by
  intro x hx
  rw [linearOp,linearOp,h.even x hx,hess_even hR hu he hx]

theorem OperatorData.boundary_even (h : OperatorData R A B) (hR : 0 < R)
    (hu : C2 R u) (he : EvenOn R u) : EvenOn R (boundaryOp B u) := by
  intro x hx
  rw [boundaryOp,boundaryOp,h.parity x hx,he _ hx,← inner_gradient_left,
    even_grad hR hu he hx,inner_neg_neg,inner_gradient_left]

structure InverseData (R : ℝ) (α : ℝ≥0) (m : ℕ) (A : E n → DualMat n) (B : E n → ℝ)
    : Prop extends OperatorData R A B where
  exists_sol : ∀ f g, Regular R α m f → EvenOn R f →
    Regular R α (m+1) g → EvenOn R g → ∃ u, C2 R u ∧ Regular R α (m+2) u ∧ EvenOn R u ∧
      EqOn (linearOp A u) f (disk n R) ∧ ∀ x, ‖x‖ = R → boundaryOp B u x = g x
  unique : ∀ u v, C2 R u → C2 R v → EvenOn R u → EvenOn R v →
    EqOn (linearOp A u) (linearOp A v) (disk n R) →
    (∀ x, ‖x‖ = R → boundaryOp B u x = boundaryOp B v x) → EqOn u v (disk n R)


end CapillaryLp.DiskSpace

