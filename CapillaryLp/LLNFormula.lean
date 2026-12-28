import CapillaryLp.Principal
import CapillaryLp.RimNull
import CapillaryLp.Disk

/-! # The operators of Li, Liu and Nguyen on a Euclidean ball

The boundary expressions in (3.1), (3.2) and (3.8) are evaluated at points
of norm R. The function h represents a trace by restriction to the sphere.
The coefficients A and β are frozen before applying the operator to u.
-/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}


def outward (R : ℝ) (x : E n) : E n := R⁻¹ • x

def directional (a : E n) (u : E n → ℝ) (x : E n) : ℝ := fderiv ℝ u x a

def lap (u : E n → ℝ) (x : E n) : ℝ := ∑ i : Fin n, D2 u x (e i) (e i)

def tangentialLap (R : ℝ) (h : E n → ℝ) (x : E n) : ℝ :=
  lap h x - D2 h x (outward R x) (outward R x) -
    ((n:ℝ) - 1) / R * fderiv ℝ h x (outward R x)

def S₁ (y : E n → ℝ) := lap y

def S₂ (R : ℝ) (y : E n → ℝ) (x : E n) := fderiv ℝ y x (outward R x) + y x

def T (R : ℝ) (h : E n → ℝ) (x : E n) := tangentialLap R h x - h x

def J (R : ℝ) (y h : E n → ℝ) (x : E n) : ℝ × ℝ × ℝ :=
  (S₁ y x, S₂ R y x, T R h x)

def P₁ (A : E n → DualMat n) (N : ℝ) (u : E n → ℝ) (x : E n) :=
  A x (Hess (lap u) x) - N * A x (Hess u x)

def P₂ (R : ℝ) (A : E n → DualMat n) (u : E n → ℝ) (x : E n) :=
  A x (matOf n (D3 u x (outward R x)))

def P₃ (R : ℝ) (β : E n → E n) (N : ℝ) (u : E n → ℝ) (x : E n) :=
  (∑ i : Fin n, β x i * tangentialLap R (directional (e i) u) x) -
    N * fderiv ℝ u x (β x) - N * u x

def P (R : ℝ) (A : E n → DualMat n) (β : E n → E n) (N : ℝ) (u : E n → ℝ)
    (x : E n) : ℝ × ℝ × ℝ := (P₁ A N u x, P₂ R A u x, P₃ R β N u x)

def reflect (u : E n → ℝ) (x : E n) := u (-x)

@[simp] theorem outward_neg (R : ℝ) (x : E n) : outward R (-x) = -outward R x := by
  simp [outward]

theorem outward_unit (hR : 0 < R) (hx : ‖x‖ = R) : ‖outward R x‖ = 1 := by
  rw [outward,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),hx,inv_mul_cancel₀ hR.ne']

theorem lap_c2 (hu : C4 R u) : C2 R (lap u) := by
  intro x hx
  exact ContDiffAt.sum (fun i _ => cd4_pair (hu _ hx) (e i) (e i))

theorem directional_c2 (hu : C3 R u) (a : E n) : C2 R (directional a u) :=
  fun _ hx => ((hu _ hx).fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_const

end CapillaryLp.DiskSpace.LLN
