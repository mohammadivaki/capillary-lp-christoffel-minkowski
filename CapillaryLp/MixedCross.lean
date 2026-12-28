import CapillaryLp.PrincipalSlot
import CapillaryLp.Ellipticity

/-! # The linearization in a principal direction -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {H P Y Z : Mat n} {a b : E n}

theorem lin_cross (hk : 1 ≤ k) (hkn : k ≤ n) (hh : H.IsHermitian) (hp : 0 < scaledSigma k x H)
    {t : ℝ} (he : act H a = t • act (Hess w x) a) (hb : ⟪b,a⟫ = 0) :
    lin k x H (symOuter (act (Hess w x) a) b) = 0 := by
  have he' : act H a = (t / w x) • act (flatMetric x) a := by
    rw [flatMetric,act_smul,smul_smul,div_mul_cancel₀ _ (w_pos x).ne',he]
  have hl := (slot_cross hkn hh (flatMetric_pos x).isHermitian he' hb).resolve_right (by omega)
  rw [show act (flatMetric x) a = w x • act (Hess w x) a from act_smul _ _ _,
    symOuter_smul,map_smul,smul_eq_mul,mul_eq_zero] at hl
  rw [lin_eq hk hkn hp,hl.resolve_left (w_pos x).ne',mul_zero]

end CapillaryLp

