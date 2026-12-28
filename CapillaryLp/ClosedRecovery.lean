import CapillaryLp.ClosedResidue

/-! # Recovery of ordinary derivatives on the closed disk -/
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


theorem stretch_reg (hr : RangeCondition R α) (n m : ℕ) :
    Regular R α m (fun x : E n => stretch R x ^ 2) :=
  regular_smooth hr.high.le (fun _ _ => ((stretch_cd R n).pow 2).contDiffAt) m

theorem radial_reg (hr : RangeCondition R α) (ha : PrincipalPart R α A) (hs : Smooth R A)
    (ht : Regular R α m (fun x => residue R x (D2 u x)))
    (hg : Regular R α m (linearOp A u)) : Regular R α m (fun x => D2 u x x x) := by
  have hh := Regular.ap (X:=Mat n) (Y:=ℝ) (regular_smooth hr.high.le hs m)
    (ht.linear (matOf n)) hr.low
  have hi := regular_smooth (n:=n) (R:=R) (f:=id) hr.high.le (fun _ _ => contDiffAt_id) m
  have hc := (((stretch_reg hr n m).mul hg hr.low).sub hh).add ((ht.ap hi hr.low).ap hi hr.low)
  have he (x) (hx : x ∈ disk n R) := (normalCoeff_pos hr.pos hx (ha.pos x hx)).ne'
  refine (hc.div (normal_reg hr hs m) hr.low he).congr ?_
  intro x hx
  simp only [id_eq]
  rw [div_eq_iff (he x hx),mul_comm (D2 u x x x),normalCoeff_mul,matOf_Hess]
  rfl

theorem linear_up (hr : RangeCondition R α) (ha : PrincipalPart R α A) (hs : Smooth R A)
    (hu : C2 R u) (hf : Regular R α (m+1) u)
    (ht : ∀ a, Regular R α (m+1) (fun x => fderiv ℝ u x (dir R a x)))
    (hg : Regular R α m (linearOp A u)) : Regular R α (m+2) u := by
  have hh := residue_reg hr hu hf ht
  have h₀ := radial_reg hr ha hs hh hg
  have h₁ := regular_smooth (n:=n) (R:=R) (f:=fun x => trim R x ^ 2) hr.high.le
    (fun _ _ => ((trim_cd R n).pow 2).contDiffAt) m
  have h₂ := regular_smooth (n:=n) (R:=R) (f:=spoke) hr.high.le
    (fun _ _ => (spoke_cd n).contDiffAt) m
  have he := hh.add ((h₁.mul h₀ hr.low).smul h₂ hr.low)
  have hi := (stretch_reg hr n m).inv hr.low (fun x _ => (pow_pos (stretch_pos hr.pos x) 2).ne')
  apply Regular.of_hess hr.high.le hu
  refine (hi.smul he hr.low).congr ?_
  intro x _
  simp only
  rw [residue,sub_add_cancel,inv_smul_smul₀ (pow_pos (stretch_pos hr.pos x) 2).ne']


end CapillaryLp.DiskSpace

