import CapillaryLp.RankEquation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # The inward normal geodesic and parallel transport in the round metric -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {x a : E n}

/-- Unit parallel vector fields along a curve with velocity `v`, near the initial point. -/
def UnitParallel (γ v e : ℝ → E n) : Prop :=
  ∀ᶠ t in 𝓝 0, HasDerivAt e (-connection (γ t) (v t) (e t)) t ∧
    metric (γ t) (e t) (e t) = 1

structure InwardGeodesic (R : ℝ) (x : E n) (γ v : ℝ → E n) : Prop where
  start : γ 0 = x
  inward : v 0 = -mu R x
  velocity : ∀ᶠ t in 𝓝 0, HasDerivAt γ (v t) t
  geodesic : UnitParallel γ v v
  inside : ∀ᶠ t in 𝓝[>] 0, ‖γ t‖ < R

namespace Meridian

def axis (R : ℝ) (x : E n) := R⁻¹ • x

def curve (R : ℝ) (x : E n) (t : ℝ) := Real.tan (Real.arctan R - t) • axis R x

def velocity (R : ℝ) (x : E n) (t : ℝ) := -(w (curve R x t) ^ 2) • axis R x

theorem axis_norm (hR : 0 < R) (hx : ‖x‖ = R) : ‖axis R x‖ = 1 := by
  rw [axis,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),hx,inv_mul_cancel₀ hR.ne']

theorem curve_w (hR : 0 < R) (hx : ‖x‖ = R) (t : ℝ) :
    w (curve R x t) ^ 2 = 1 + Real.tan (Real.arctan R - t) ^ 2 := by
  rw [w_sq,curve,norm_smul,axis_norm hR hx,mul_one,Real.norm_eq_abs,sq_abs]

theorem curve_deriv (hR : 0 < R) (hx : ‖x‖ = R) :
    ∀ᶠ t in 𝓝 0, HasDerivAt (curve R x) (velocity R x t) t := by
  have hc : Continuous (fun t => Real.cos (Real.arctan R - t)) :=
    Real.continuous_cos.comp (continuous_const.sub continuous_id')
  filter_upwards [hc.continuousAt.eventually_ne
    (show Real.cos (Real.arctan R - 0) ≠ 0 by simpa using (Real.cos_arctan_pos R).ne')] with t ht
  have hd := (Real.hasDerivAt_tan ht).comp t ((hasDerivAt_id' t).const_sub (Real.arctan R))
  rw [velocity,curve_w hR hx]
  simpa only [one_div,← Real.inv_one_add_tan_sq ht,inv_inv,mul_neg_one,Function.comp_def,curve]
    using! hd.smul_const (axis R x)

theorem velocity_unit (hR : 0 < R) (hx : ‖x‖ = R) (t : ℝ) :
    metric (curve R x t) (velocity R x t) (velocity R x t) = 1 := by
  have hh : ⟪curve R x t,axis R x⟫ = Real.tan (Real.arctan R - t) := by
    rw [curve,real_inner_smul_left,real_inner_self_eq_norm_sq,axis_norm hR hx,one_pow,mul_one]
  rw [metric_eq,D2_w,velocity,real_inner_smul_left,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,axis_norm hR hx,hh]
  have hw := w_pos (curve R x t)
  field_simp
  nlinarith only [curve_w hR hx t]

theorem velocity_parallel (hR : 0 < R) (hx : ‖x‖ = R) :
    UnitParallel (curve R x) (velocity R x) (velocity R x) := by
  filter_upwards [curve_deriv hR hx] with t ht
  refine ⟨?_,velocity_unit hR hx t⟩
  have hd := (w_diff _).hasFDerivAt.comp_hasDerivAt t ht
  have he := ((hd.mul hd).neg).smul_const (axis R x)
  simp only [Function.comp_def,Pi.neg_apply,← pow_two] at he
  rw [connection]
  convert! he using 1
  simp only [velocity,smul_smul,← sub_smul,← neg_smul]
  congr 1
  have hw := w_pos (curve R x t)
  field_simp
  ring

theorem geodesic (hR : 0 < R) (hx : ‖x‖ = R) :
    InwardGeodesic R x (curve R x) (velocity R x) := by
  have h₀ : curve R x 0 = x := by
    rw [curve,sub_zero,Real.tan_arctan,axis,smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
  refine ⟨h₀,?_,curve_deriv hR hx,velocity_parallel hR hx,?_⟩
  · rw [velocity,h₀,axis,smul_smul,neg_mul,neg_smul,mu,div_eq_mul_inv]
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (Real.arctan_pos.mpr hR))] with t ht ht'
    have h₁ : 0 < Real.arctan R - t := sub_pos.mpr ht'
    have h₂ : Real.arctan R - t < Real.arctan R := sub_lt_self _ ht
    have h₃ := Real.tan_pos_of_pos_of_lt_pi_div_two h₁ (h₂.trans (Real.arctan_lt_pi_div_two R))
    rw [curve,norm_smul,axis_norm hR hx,mul_one,Real.norm_eq_abs,abs_of_pos h₃]
    simpa using Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two h₁.le
      (Real.arctan_lt_pi_div_two R) h₂

/-- The extension of a unit angular direction by parallel transport. -/
theorem tangent_parallel (hR : 0 < R) (hx : ‖x‖ = R) (ha : ‖a‖ = 1) (htan : ⟪x,a⟫ = 0) :
    UnitParallel (curve R x) (velocity R x) (fun t => w (curve R x t) • a) := by
  filter_upwards [curve_deriv hR hx] with t ht
  have hh : ⟪curve R x t,a⟫ = 0 := by
    rw [curve,axis,real_inner_smul_left,real_inner_smul_left,htan,mul_zero,mul_zero]
  have hw := w_pos (curve R x t)
  constructor
  · have hd := (w_diff _).hasFDerivAt.comp_hasDerivAt t ht
    have h₁ : fderiv ℝ w (curve R x t) (w (curve R x t) • a) = 0 := by
      rw [D_w,real_inner_smul_right,hh,mul_zero,zero_div]
    rw [connection,h₁,zero_div,zero_smul,sub_zero,smul_smul,neg_mul,div_mul_cancel₀ _ hw.ne',
      neg_smul,neg_neg]
    exact hd.smul_const a
  · rw [metric_eq,D2_w,real_inner_smul_left,real_inner_smul_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,ha,hh]
    field_simp
    ring

end Meridian

end CapillaryLp
