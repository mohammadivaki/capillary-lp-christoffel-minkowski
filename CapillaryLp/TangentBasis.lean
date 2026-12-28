import CapillaryLp.HighTangential

/-! # Polynomial vector fields tangent to the rim -/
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


def stretch (R : ℝ) (x : E n) := R^2 * (R^2 + ⟪x,x⟫)
def trim (R : ℝ) (x : E n) := 3 * R^2 - ⟪x,x⟫
def dir (R : ℝ) (a x : E n) := stretch R x • a - (trim R x * ⟪x,a⟫) • x

theorem stretch_cd (R : ℝ) (n : ℕ) : ContDiff ℝ ∞ (stretch (n:=n) R) :=
  contDiff_const.mul (contDiff_const.add (contDiff_id.inner ℝ contDiff_id))

theorem trim_cd (R : ℝ) (n : ℕ) : ContDiff ℝ ∞ (trim (n:=n) R) :=
  contDiff_const.sub (contDiff_id.inner ℝ contDiff_id)

theorem dir_cd (R : ℝ) (a : E n) : ContDiff ℝ ∞ (dir R a) :=
  ((stretch_cd R n).smul contDiff_const).sub
    (((trim_cd R n).mul (contDiff_id.inner ℝ contDiff_const)).smul contDiff_id)

theorem stretch_pos (hR : 0 < R) (x : E n) : 0 < stretch R x := by
  rw [stretch,real_inner_self_eq_norm_sq]
  positivity

theorem trim_pos (hR : 0 < R) (hx : x ∈ disk n R) : 0 < trim R x := by
  rw [trim,real_inner_self_eq_norm_sq]
  nlinarith [mem_disk.mp hx,norm_nonneg x]

theorem trim_le (R : ℝ) (x : E n) : trim R x * ⟪x,x⟫ ≤ stretch R x := by
  unfold stretch trim
  nlinarith [sq_nonneg (R^2-⟪x,x⟫)]

theorem dir_tangent (R : ℝ) (a : E n) : Tangent R (dir R a) := by
  have hc := dir_cd R a
  refine ⟨fun _ _ => hc.contDiffAt,fun x hx => ?_,fun x hx => ?_⟩
  · rw [dir,inner_sub_right,real_inner_smul_right,real_inner_smul_right,stretch,trim,
      real_inner_self_eq_norm_sq,hx]
    ring
  have hd := line_deriv x x 0
  have hs := hd.inner ℝ hd
  have hh := hd.inner ℝ (hasDerivAt_const (0:ℝ) a)
  have he := (((hs.const_add (R^2)).const_mul (R^2)).smul_const a).sub
    ((((hs.const_sub (3*R^2)).mul hh)).smul hd)
  have hr := (fderiv_line (hc.differentiable (by simp) x) x).unique he
  rw [hr,dir,stretch,trim]
  simp only [Pi.mul_apply,zero_smul,add_zero,inner_zero_right,zero_add,real_inner_self_eq_norm_sq,hx]
  module

def spoke (x : E n) : Bil n := (innerSL ℝ x).smulRight (innerSL ℝ x)

theorem spoke_eq (x a b : E n) : spoke x a b = ⟪x,a⟫ * ⟪x,b⟫ := rfl

theorem spoke_cd (n : ℕ) : ContDiff ℝ ∞ (spoke (n:=n)) :=
  ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (E n) (Form n)).contDiff.comp
    (innerSL ℝ (E:=E n)).contDiff).clm_apply (innerSL ℝ (E:=E n)).contDiff

theorem matOf_spoke (x : E n) : matOf n (spoke x) = CapillaryLp.outer x x := by
  ext i j
  change ⟪x,e i⟫ * ⟪x,e j⟫ = x i * x j
  simp [e]


end CapillaryLp.DiskSpace

