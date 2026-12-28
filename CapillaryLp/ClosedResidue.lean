import CapillaryLp.NormalDenominator
import CapillaryLp.SecondIso

/-! # The Hessian from the tangential derivatives and the equation -/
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


theorem mixed_reg (hr : RangeCondition R α) (hu : C2 R u) (hf : Regular R α (m+1) u)
    {V : E n → E n} (hs : Smooth R V)
    (ht : Regular R α (m+1) (fun x => fderiv ℝ u x (V x))) :
    Regular R α m (fun x => D2 u x (V x)) := by
  have hd (x) (hx : x ∈ disk n R) := (hs x hx).differentiableAt (by simp)
  have he := ht.diff hr.pos (fun x hx => (hu.diffD hx).clm_apply (hd x hx))
  have hg := hf.diff hr.pos (fun _ hx => hu.diff hx)
  have hv := regular_smooth hr.high.le (smooth_d hs) m
  apply Regular.clm hr.high.le
  intro b
  refine ((he.eval b).sub (hg.ap (hv.eval b) hr.low)).congr ?_
  intro x hx
  simp only
  rw [D_field (hu _ hx) (hd _ hx),add_sub_cancel_left]
  exact hu.symm hx b (V x)

theorem residue_reg (hr : RangeCondition R α) (hu : C2 R u) (hf : Regular R α (m+1) u)
    (ht : ∀ a, Regular R α (m+1) (fun x => fderiv ℝ u x (dir R a x))) :
    Regular R α m (fun x => residue R x (D2 u x)) := by
  apply Regular.clm hr.high.le
  intro a
  apply Regular.clm hr.high.le
  intro b
  have h₁ := regular_smooth (n:=n) (R:=R) (f:=stretch R) hr.high.le
    (fun _ _ => (stretch_cd R n).contDiffAt) m
  have h₂ := regular_smooth (R:=R) (f:=fun x => trim R x * ⟪x,a⟫) hr.high.le
    (fun _ _ => (trim_cd R n).contDiffAt.mul (contDiffAt_id.inner ℝ contDiffAt_const)) m
  have hi := regular_smooth (n:=n) (R:=R) (f:=id) hr.high.le (fun _ _ => contDiffAt_id) m
  have h₃ := (mixed_reg hr hu hf (dir_tangent R a).reg (ht a)).eval b
  have h₄ := (mixed_reg hr hu hf (dir_tangent R b).reg (ht b)).ap hi hr.low
  refine ((h₁.mul h₃ hr.low).add (h₂.mul h₄ hr.low)).congr ?_
  intro x hx
  simp only [id_eq]
  rw [residue_eq,hu.symm hx x (dir R b x)]

theorem normal_reg (hr : RangeCondition R α) (hs : Smooth R A) (m : ℕ) :
    Regular R α m (fun x => normalCoeff R x (A x)) := by
  have ht := regular_smooth (n:=n) (R:=R) (f:=fun x => trim R x ^ 2) hr.high.le
    (fun _ _ => ((trim_cd R n).pow 2).contDiffAt) m
  have hp := regular_smooth (n:=n) (R:=R) (f:=spoke) hr.high.le
    (fun _ _ => (spoke_cd n).contDiffAt) m
  have hg := regular_smooth (n:=n) (R:=R) (f:=radialGap R) hr.high.le
    (fun _ _ => (radialGap_cd R n).contDiffAt) m
  exact (ht.mul (Regular.ap (X:=Mat n) (Y:=ℝ) (regular_smooth hr.high.le hs m)
    (hp.linear (matOf n)) hr.low) hr.low).add hg


end CapillaryLp.DiskSpace

