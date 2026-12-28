import CapillaryLp.Higher

/-! # The change of chart centered at a given normal -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {z : E n}

def tilt (x : E n) : E n →L[ℝ] ℝ := (-(w x^2)⁻¹) • innerSL ℝ x

def factor (x z : E n) := 1 + tilt x z

def recenter (x z : E n) := x + (factor x z)⁻¹ • z

def pull (x : E n) (u : E n → ℝ) (z : E n) := factor x z * u (recenter x z)

theorem tilt_eq (x z : E n) : tilt x z = -⟪x,z⟫ / w x^2 := by
  simp [tilt,div_eq_mul_inv,mul_comm]

@[simp] theorem factor_zero (x : E n) : factor x 0 = 1 := by simp [factor]
@[simp] theorem recenter_zero (x : E n) : recenter x 0 = x := by simp [recenter]
@[simp] theorem pull_zero (x : E n) (u : E n → ℝ) : pull x u 0 = u x := by simp [pull]

theorem factor_cd (x z : E n) {m : WithTop ℕ∞} : ContDiffAt ℝ m (factor x) z :=
  contDiffAt_const.add (tilt x).contDiff.contDiffAt

theorem recenter_cd (h : factor x z ≠ 0) {m : WithTop ℕ∞} : ContDiffAt ℝ m (recenter x) z :=
  contDiffAt_const.add (((factor_cd x z).inv h).smul contDiffAt_id)

theorem recenter_cd0 (x : E n) {m : WithTop ℕ∞} : ContDiffAt ℝ m (recenter x) 0 :=
  recenter_cd (by simp)

theorem factor_pos (x : E n) : ∀ᶠ z in 𝓝 0, 0 < factor x z :=
  (factor_cd (m := 1) x 0).continuousAt.eventually (lt_mem_nhds (by simp))

theorem pull_cd (h : factor x z ≠ 0) {m : WithTop ℕ∞}
    (hu : ContDiffAt ℝ m u (recenter x z)) : ContDiffAt ℝ m (pull x u) z :=
  (factor_cd x z).mul (hu.comp z (recenter_cd h))

theorem pull_cd0 {m : WithTop ℕ∞} (hu : ContDiffAt ℝ m u x) :
    ContDiffAt ℝ m (pull x u) 0 := pull_cd (by simp) (by rwa [recenter_zero])

theorem D_factor (x z : E n) : fderiv ℝ (factor x) z = tilt x :=
  ((tilt x).hasFDerivAt.const_add 1).fderiv

theorem D_recenter_zero (x : E n) : fderiv ℝ (recenter x) 0 = ContinuousLinearMap.id ℝ (E n) := by
  have hi : DifferentiableAt ℝ (fun z => (factor x z)⁻¹) 0 :=
    ((factor_cd (m := 1) x 0).differentiableAt one_ne_zero).inv (by simp)
  have hd := hi.hasFDerivAt.smul (hasFDerivAt_id (𝕜 := ℝ) (0:E n))
  have he := (hd.const_add x).fderiv
  refine he.trans ?_
  simp

theorem D_pull_zero (hu : DifferentiableAt ℝ u x) (a : E n) :
    fderiv ℝ (pull x u) 0 a = fderiv ℝ u x a + tilt x a * u x := by
  have hu' : DifferentiableAt ℝ u (recenter x 0) := by rwa [recenter_zero]
  have hc := (recenter_cd0 (m := 1) x).differentiableAt one_ne_zero
  change fderiv ℝ (fun z => factor x z * (u ∘ recenter x) z) 0 a = _
  rw [fderiv_fun_mul ((factor_cd (m := 1) x 0).differentiableAt one_ne_zero)
    (hu'.comp 0 hc),fderiv_comp _ hu' hc,D_factor,D_recenter_zero]
  simp [mul_comm]

end CapillaryLp

