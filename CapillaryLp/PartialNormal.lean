import CapillaryLp.TangentBasis

/-! # The part of the third derivative determined by tangential differentiation -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F H : ι → E n → X} {G : ι → E n → Y}
    {V : E n → E n} {m : ℕ}

variable {d : Orders n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {A : ι → E n → DualMat n} {U W : ι → E n → ℝ} {k : ℕ}

variable {B : ι → E n → Bil n} {u : E n → ℝ} {a b c : E n}

def residue (R : ℝ) (x : E n) (B : Bil n) : Bil n :=
  stretch R x ^ 2 • B - (trim R x ^ 2 * B x x) • spoke x

theorem residue_eq (R : ℝ) (x : E n) (B : Bil n) (a b : E n) :
    residue R x B a b = stretch R x * B (dir R a x) b +
      (trim R x * ⟪x,a⟫) * B x (dir R b x) := by
  simp [residue,spoke_eq,dir]
  ring

theorem residue_smooth {i : ι} (hB : Smooth R (B i)) :
    Smooth R (fun x => residue R x (B i x)) := by
  intro x hx
  have hc := (hB x hx).clm_apply contDiffAt_id
  exact (((stretch_cd R n).contDiffAt.pow 2).smul (hB x hx)).sub
    ((((trim_cd R n).contDiffAt.pow 2).mul (hc.clm_apply contDiffAt_id)).smul
      (spoke_cd n).contDiffAt)

theorem residue_D3 (R : ℝ) (hu : ContDiffAt ℝ 3 u x) (c a b : E n) :
    residue R x (D3 u x c) a b = stretch R x * D3 u x (dir R a x) c b +
      (trim R x * ⟪x,a⟫) * D3 u x (dir R b x) c x := by
  rw [residue_eq,D3_left hu c (dir R a x),D3_right hu c x (dir R b x),D3_left hu c (dir R b x)]

theorem residue_bound (hu : ∀ i, Smooth R (U i)) (c : E n)
    (hh : Bounded R α (orders n R m) (fun i => D2 (U i))) :
    Bounded R α (orders n R m) (fun i x => residue R x (D3 (U i) x c)) := by
  have hr := hh.range
  apply Bounded.clm hr
  intro a
  apply Bounded.clm hr
  intro b
  have h₁ := invariant (ι:=ι) hr (f:=stretch R) (fun _ _ => (stretch_cd R n).contDiffAt)
    (orders n R m)
  have h₂ := invariant (ι:=ι) hr (f:=fun x => trim R x * ⟪x,a⟫)
    (fun _ _ => (trim_cd R n).contDiffAt.mul (contDiffAt_id.inner ℝ contDiffAt_const))
    (orders n R m)
  have h₃ := ((hh.along (dir_tangent R a)).eval c).eval b
  have h₄ := ((hh.along (dir_tangent R b)).eval c).clm_var (a:=id) (fun _ _ => contDiffAt_id)
  refine ((h₁.mul h₃).add (h₂.mul h₄)).congr ?_ ?_
  · intro i x hx
    have hc := field_smooth (V:=fun _ => c) (fun _ _ => contDiffAt_const) hh.smooth i
    exact ((residue_smooth hc x hx).clm_apply contDiffAt_const).clm_apply contDiffAt_const
  exact fun i _ hx => (residue_D3 R ((hu i _ hx).of_le (by simp)) c a b).symm


end CapillaryLp.DiskSpace

