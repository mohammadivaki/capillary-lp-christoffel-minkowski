import CapillaryLp.Covariance

/-! # The right side of the equation in affine coordinates -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {k : ℕ} {q r s : ℝ} {φ : E n → ℝ} {g : E n}

/-- The mixed discriminant prescribed at the point x with support value r. -/
def rhs (k : ℕ) (q : ℝ) (φ : E n → ℝ) (x : E n) (r : ℝ) :=
  (r / w x) ^ (q-1) * φ x / ((n.choose k:ℝ) * w x ^ (n + 2))

theorem rhs_pos (hk : k ≤ n) (hφ : 0 < φ x) (hr : 0 < r) (q : ℝ) :
    0 < rhs k q φ x r := by
  have hh : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have := w_pos x
  unfold rhs
  positivity

theorem rhs_mono (hk : k ≤ n) (hq : 1 ≤ q) (hφ : 0 < φ x) (hr : 0 ≤ r) (hrs : r ≤ s) :
    rhs k q φ x r ≤ rhs k q φ x s := by
  have hh : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hw := (w_pos x).le
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (div_nonneg hr hw) (div_le_div_of_nonneg_right hrs hw)
      (sub_nonneg.mpr hq)) hφ.le) (by positivity)

theorem Solves.area_eq (hu : Solves R k q φ u) (hk : k ≤ n) (hx : x ∈ disk n R) :
    area k u x = rhs k q φ x (u x) := by
  have he := hu.eqn x hx
  rw [sigma,support,det_Hess_w] at he
  have hh : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have := w_pos x
  rw [rhs,← he]
  field_simp

def tangentValue (x : E n) (r : ℝ) (g y : E n) : ℝ := r + ⟪g,y-x⟫

@[simp] theorem tangentValue_self (x : E n) (r : ℝ) (g : E n) :
    tangentValue x r g x = r := by simp [tangentValue]

theorem Cap.tangent_bound (hu : Cap R u) (hx : x ∈ disk n R) (hy : y ∈ disk n R) :
    tangentValue x (u x) (gradient u x) y ≤ u y := by
  rw [tangentValue,inner_gradient_left,← plane_point]
  exact hu.le hx hy

def testDensity (k : ℕ) (q : ℝ) (φ : E n → ℝ) (x : E n) (r : ℝ) (g z : E n) :=
  (rhs k q φ (recenter x z) (tangentValue x r g (recenter x z)) /
    factor x z ^ (n+2) / rhs k q φ x r) ^ ((k:ℝ)⁻¹)

theorem testDensity_zero (hk : k ≤ n) (hφ : 0 < φ x) (hr : 0 < r) (q : ℝ) (g : E n) :
    testDensity k q φ x r g 0 = 1 := by
  simp [testDensity,(rhs_pos hk hφ hr q).ne']

theorem testDensity_pow (hk : 1 ≤ k) (hkn : k ≤ n) (hφ : 0 < φ x) (hr : 0 < r)
    {z : E n} (hp : 0 < factor x z) (hφ' : 0 < φ (recenter x z))
    (ht : 0 < tangentValue x r g (recenter x z)) (q : ℝ) :
    testDensity k q φ x r g z ^ k * rhs k q φ x r =
      rhs k q φ (recenter x z) (tangentValue x r g (recenter x z)) / factor x z^(n+2) := by
  have ha := rhs_pos hkn hφ hr q
  have hb := rhs_pos hkn hφ' ht q
  have h0 : (k:ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [testDensity,← Real.rpow_natCast,Real.rpow_inv_rpow (by positivity) h0,
    div_mul_cancel₀ _ ha.ne']

end CapillaryLp

