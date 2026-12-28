import CapillaryLp.Ellipticity

/-! # Dependence of the reference form on the normal -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {H P Y Z : Mat n} {a b : E n}

def drift (x : E n) := (w x ^ 2)⁻¹ • x

theorem drift_cd (x : E n) : ContDiffAt ℝ 2 drift x :=
  (((w_cd2 x).pow 2).inv (pow_ne_zero _ (w_pos x).ne')).smul contDiffAt_id

theorem drift_inner (x a : E n) : w x ^ 2 * ⟪drift x,a⟫ = ⟪x,a⟫ := by
  rw [drift,real_inner_smul_left,mul_inv_cancel_left₀ (pow_ne_zero _ (w_pos x).ne')]

theorem act_flatMetric (x a : E n) :
    act (flatMetric x) a = a - ⟪x,a⟫ • drift x := by
  rw [flatMetric_eq,act_add,act_one,act_smul,← show outer x x = vecMulVec x.ofLp x.ofLp from rfl,act_outer,drift,smul_smul,smul_smul]
  module

theorem D_w_sq (x a : E n) : HasDerivAt (fun t : ℝ => w (x + t • a)^2) (2 * ⟪x,a⟫) 0 := by
  have he := (fderiv_line (w_diff x) a).pow 2
  refine he.congr_deriv ?_
  norm_num [D_w]
  have := w_pos x
  field_simp

theorem D_flatMetric (x a : E n) :
    fderiv ℝ flatMetric x a = -symOuter (act (flatMetric x) a) (drift x) := by
  have ht := (D_w_sq x a).inv (by simp [(w_pos x).ne'])
  have hs : HasDerivAt (fun t : ℝ => outer (x+t • a) (x+t • a)) (symOuter a x) 0 :=
    (Jet.poly (outer x x) (symOuter a x) (outer a a)).first.congr_of_eventuallyEq
      (Eventually.of_forall (outer_add x a))
  have h := (ht.neg.smul hs).const_add (1:Mat n)
  have he := fderiv_line (cd2_diff (flatMetric_cd x)) a
  refine he.unique ((h.congr_of_eventuallyEq (Eventually.of_forall fun t => flatMetric_eq _)).congr_deriv ?_)
  rw [act_flatMetric]
  ext i j
  simp [drift,symOuter,outer,vecMulVec_apply]
  ring

theorem D_scaledSigma_x (hk : k ≤ n) (hh : H.IsHermitian) (x a : E n) :
    HasDerivAt (fun t : ℝ => scaledSigma k (x+t • a) H)
      (((n.choose k:ℝ) * w x^2) *
        (k * slot k H (flatMetric x) (symOuter (act H a) (drift x)))) 0 := by
  have hm := md_hasDeriv hk (hasDerivAt_const (0:ℝ) H)
    ((fderiv_line (cd2_diff (flatMetric_cd x)) a).congr_deriv (D_flatMetric x a))
  have he := ((D_w_sq x a).const_mul (n.choose k:ℝ)).mul hm
  simp only [zero_smul,add_zero,map_zero,mul_zero,zero_add,map_neg] at he
  refine he.congr_deriv ?_
  have hi := md_outer hk hh (flatMetric_pos x).isHermitian a (drift x)
  rw [← drift_inner x a]
  linarith only [congrArg (fun r : ℝ => (n.choose k:ℝ) * w x^2 * r) hi]

end CapillaryLp

