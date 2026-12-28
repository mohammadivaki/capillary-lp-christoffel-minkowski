import CapillaryLp.Parallel
import CapillaryLp.Product

/-! # The translated spherical cap and the boundary angle -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

def chart (R : ℝ) (x : E n) := normal x - pole n R

def sphericalCap (n : ℕ) (R : ℝ) : Set (Space n) :=
  {z | 0 ≤ z.2 ∧ ‖z.1‖^2 + (z.2+(Real.sqrt (1+R^2))⁻¹)^2 = 1}

def inverseChart (R : ℝ) (z : Space n) :=
  (z.2+(Real.sqrt (1+R^2))⁻¹)⁻¹ • z.1

theorem chart_model (R : ℝ) (x : E n) : chart R x = point (model R) x :=
  (point_model R x).symm

theorem inv_w_bound (hR : 0 ≤ R) (x : E n) :
    (Real.sqrt (1+R^2))⁻¹ ≤ (w x)⁻¹ ↔ x ∈ disk n R := by
  rw [inv_le_inv₀ (by positivity) (w_pos x),mem_disk]
  constructor
  · intro h
    have hh := pow_le_pow_left₀ (w_pos x).le h 2
    rw [w_sq,Real.sq_sqrt (by positivity)] at hh
    nlinarith
  · exact fun h => w_le (mem_disk.mpr h)

theorem inv_w_eq (hx : ‖x‖ = R) : (w x)⁻¹ = (Real.sqrt (1+R^2))⁻¹ := by
  rw [w_formula,hx]

theorem chart_nonneg (hR : 0 ≤ R) (x : E n) : 0 ≤ (chart R x).2 ↔ x ∈ disk n R :=
  sub_nonneg.trans (inv_w_bound hR x)

theorem chart_maps (hR : 0 ≤ R) : MapsTo (chart R) (disk n R) (sphericalCap n R) := by
  intro x hx
  refine ⟨(chart_nonneg hR x).mpr hx,?_⟩
  simp only [chart,pole,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_add_cancel]
  exact normal_unit x

@[simp] theorem inverse_chart (R : ℝ) (x : E n) : inverseChart R (chart R x) = x := by
  simp [inverseChart,chart,pole,normal,smul_smul,(w_pos x).ne']

theorem chart_inverse {z : Space n} (hz : z ∈ sphericalCap n R) :
    chart R (inverseChart R z) = z := by
  let c := (Real.sqrt (1+R^2))⁻¹
  let r := z.2+c
  have hr : 0 < r := add_pos_of_nonneg_of_pos hz.1 (by unfold c; positivity)
  have he : ‖z.1‖^2 + r^2 = 1 := hz.2
  have hw : w (r⁻¹ • z.1) = r⁻¹ := by
    refine (sq_eq_sq₀ (w_pos _).le (by positivity)).mp ?_
    rw [w_sq,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r⁻¹)]
    field_simp
    linarith
  change normal (r⁻¹ • z.1) - (0,c) = z
  rw [normal,hw,inv_inv,smul_inv_smul₀ hr.ne']
  exact Prod.ext (sub_zero z.1) (add_sub_cancel_right _ _)

theorem chart_bijective (n : ℕ) (hR : 0 < R) :
    BijOn (chart R) (disk n R) (sphericalCap n R) := by
  refine ⟨chart_maps hR.le,(show Function.LeftInverse (inverseChart R) (chart R) from
    inverse_chart R).injective.injOn,?_⟩
  intro z hz
  exact ⟨_,(chart_nonneg hR.le _).mp (by rw [chart_inverse hz]; exact hz.1),chart_inverse hz⟩

theorem model_surface (n : ℕ) (hR : 0 < R) :
    surface R (model (n := n) R) = sphericalCap n R := by
  unfold surface
  rw [← show chart (n := n) R = point (model R) from funext (chart_model R)]
  exact (chart_bijective n hR).image_eq

theorem cap_of_angle (n : ℕ) {θ : ℝ} (hc : 0 < Real.cos θ) :
    sphericalCap n (Real.tan θ) =
      {z : Space n | 0 ≤ z.2 ∧ ‖z.1‖^2 + (z.2 + Real.cos θ)^2 = 1} := by
  rw [sphericalCap,Real.inv_sqrt_one_add_tan_sq hc]

theorem contact_angle {θ : ℝ} (hc : 0 < Real.cos θ) (hx : ‖x‖ = Real.tan θ) :
    (normal x).2 = Real.cos θ := by
  rw [normal]
  exact (inv_w_eq hx).trans (Real.inv_sqrt_one_add_tan_sq hc)

theorem chart_smooth (n : ℕ) (R : ℝ) : ContDiff ℝ ∞ (chart (n := n) R) := by
  have h := (w_smooth (n := n)).inv (fun x => (w_pos x).ne')
  exact ((h.smul contDiff_id).prodMk h).sub contDiff_const

theorem inverse_smooth {z : Space n} (hz : z ∈ sphericalCap n R) :
    ContDiffAt ℝ ∞ (inverseChart R) z := by
  have hp := add_pos_of_nonneg_of_pos hz.1
    (by positivity : 0 < (Real.sqrt (1+R^2))⁻¹)
  exact ((contDiffAt_snd.add contDiffAt_const).inv hp.ne').smul contDiffAt_fst


end CapillaryLp

