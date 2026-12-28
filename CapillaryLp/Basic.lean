import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Support functions in the affine chart of the upper hemisphere

The point with coordinate x has normal (x,1)/w(x). The restriction u of the
homogeneous support function to the plane of last coordinate 1 equals w times
the spherical support function. The last coordinate of the inverse Gauss map
is u(x) − Du(x)x.
-/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp


abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev Space (n : ℕ) := E n × ℝ
abbrev disk (n : ℕ) (R : ℝ) : Set (E n) := closedBall 0 R

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

@[simp] theorem mem_disk : x ∈ disk n R ↔ ‖x‖ ≤ R := by
  simp [disk, Metric.mem_closedBall]

theorem zero_mem_disk (n : ℕ) (hR : 0 ≤ R) : (0 : E n) ∈ disk n R := by simpa

theorem disk_compact (n : ℕ) (R : ℝ) : IsCompact (disk n R) :=
  isCompact_closedBall _ _

theorem disk_convex (n : ℕ) (R : ℝ) : Convex ℝ (disk n R) :=
  convex_closedBall _ _

/-- The factor relating affine and spherical supports. -/
def w (x : E n) : ℝ := Real.sqrt (1 + ⟪x,x⟫)

/-- The affine support of the model cap with contact angle arctan R. -/
def model (R : ℝ) (x : E n) : ℝ := w x - (Real.sqrt (1 + R^2))⁻¹

def normal (x : E n) : Space n := ((w x)⁻¹ • x, (w x)⁻¹)

def height (u : E n → ℝ) (x : E n) : ℝ := u x - fderiv ℝ u x x

/-- Inverse Gauss parametrization. -/
def point (u : E n → ℝ) (x : E n) : Space n := (gradient u x, height u x)

/-- Pairing with the unnormalized normal (x,1). -/
def plane (z : Space n) (x : E n) : ℝ := ⟪z.1,x⟫ + z.2

def body (R : ℝ) (u : E n → ℝ) : Set (Space n) :=
  {z | 0 ≤ z.2 ∧ ∀ x ∈ disk n R, plane z x ≤ u x}

def surface (R : ℝ) (u : E n → ℝ) : Set (Space n) := point u '' disk n R

def Robin (R : ℝ) (u : E n → ℝ) : Prop :=
  ∀ x, ‖x‖ = R → fderiv ℝ u x x = u x

def EvenOn (R : ℝ) (u : E n → ℝ) : Prop :=
  ∀ x ∈ disk n R, u (-x) = u x

abbrev D2 (u : E n → ℝ) (x : E n) : E n →L[ℝ] E n →L[ℝ] ℝ :=
  fderiv ℝ (fderiv ℝ u) x

def C2 (R : ℝ) (u : E n → ℝ) : Prop := ∀ x ∈ disk n R, ContDiffAt ℝ 2 u x

/-- A strictly convex support in the Gauss coordinates of the cap. -/
structure Cap (R : ℝ) (u : E n → ℝ) : Prop where
  reg : C2 R u
  pos : ∀ x ∈ disk n R, ∀ h : E n, h ≠ 0 → 0 < D2 u x h h
  robin : Robin R u

theorem C2.diff (hu : C2 R u) (hx : x ∈ disk n R) : DifferentiableAt ℝ u x :=
  (hu x hx).differentiableAt (by simp)

theorem C2.diffD (hu : C2 R u) (hx : x ∈ disk n R) :
    DifferentiableAt ℝ (fderiv ℝ u) x :=
  ((hu x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

theorem C2.cont (hu : C2 R u) : ContinuousOn u (disk n R) :=
  fun x hx => (hu x hx).continuousAt.continuousWithinAt

theorem C2.symm (hu : C2 R u) (hx : x ∈ disk n R) (a b : E n) :
    D2 u x a b = D2 u x b a :=
  (hu x hx).isSymmSndFDerivAt (by simp) _ _

theorem plane_point (u : E n → ℝ) (x y : E n) :
    plane (point u x) y = u x + fderiv ℝ u x (y-x) := by
  simp only [point, plane, height, inner_gradient_left, map_sub]
  ring

@[simp] theorem plane_point_self (u : E n → ℝ) (x : E n) :
    plane (point u x) x = u x := by simp [plane_point]

theorem height_boundary (hu : Robin R u) (hx : ‖x‖ = R) : height u x = 0 := by
  simp [height,hu x hx]

@[simp] theorem height_zero (u : E n → ℝ) : height u 0 = u 0 := by simp [height]

theorem height_cont (hu : C2 R u) : ContinuousOn (height u) (disk n R) :=
  hu.cont.sub ((show ContinuousOn (fderiv ℝ u) (disk n R) from
    fun _ hx => (hu.diffD hx).continuousAt.continuousWithinAt).clm_apply continuousOn_id)

theorem w_formula (x : E n) : w x = Real.sqrt (1 + ‖x‖^2) := by
  rw [w, real_inner_self_eq_norm_sq]

theorem w_pos (x : E n) : 0 < w x := by rw [w_formula]; positivity

theorem w_sq (x : E n) : w x ^ 2 = 1 + ‖x‖^2 := by
  rw [w_formula, Real.sq_sqrt (by positivity)]

theorem one_le_w (x : E n) : 1 ≤ w x := by nlinarith [w_pos x, w_sq x]

@[simp] theorem w_zero : w (0 : E n) = 1 := by simp [w]

@[simp] theorem w_neg (x : E n) : w (-x) = w x := by simp [w_formula]

theorem w_le (hx : x ∈ disk n R) : w x ≤ Real.sqrt (1 + R^2) := by
  rw [w_formula]
  exact Real.sqrt_le_sqrt (by nlinarith [mem_disk.mp hx, norm_nonneg x])

theorem normal_unit (x : E n) : ‖(normal x).1‖^2 + (normal x).2^2 = 1 := by
  have hw := w_pos x
  simp only [normal, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw)]
  field_simp
  nlinarith [w_sq x]

theorem model_pos (hR : 0 < R) (x : E n) : 0 < model R x := by
  have h : 1 < Real.sqrt (1 + R^2) := by
    nlinarith [Real.sqrt_nonneg (1 + R^2), Real.sq_sqrt (by positivity : 0 ≤ 1 + R^2)]
  exact sub_pos.mpr ((inv_lt_one_of_one_lt₀ h).trans_le (one_le_w x))

theorem w_smooth : ContDiff ℝ ∞ (w (n := n)) :=
  (contDiff_const.add (contDiff_id.inner ℝ contDiff_id)).sqrt fun x => by
    simp only [id_eq, real_inner_self_eq_norm_sq]
    positivity

theorem model_smooth (R : ℝ) : ContDiff ℝ ∞ (model (n := n) R) :=
  w_smooth.sub contDiff_const

theorem model_even (n : ℕ) (R : ℝ) : EvenOn R (model (n := n) R) :=
  fun x _ => by simp [model]

end CapillaryLp

