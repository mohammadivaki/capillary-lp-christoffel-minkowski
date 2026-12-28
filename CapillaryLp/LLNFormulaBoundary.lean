import CapillaryLp.LLNFormulaTrace
import CapillaryLp.FieldCalc

/-! # Cancellation of the third derivatives in the oblique boundary equation -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

def euler (u : E n → ℝ) (x : E n) := fderiv ℝ u x x

theorem euler_c2 (hu : C3 R u) : C2 R (euler u) :=
  fun _ hx => ((hu _ hx).fderiv_right (m:=2) (by norm_num)).clm_apply contDiffAt_id

theorem D2_directional (hu : ContDiffAt ℝ 3 u x) (a b c : E n) :
    D2 (directional c u) x a b = D3 u x c a b := by
  simpa [directional,D2V] using!
    D2_field hu (show ContDiffAt ℝ 2 (fun _ : E n => c) x from contDiffAt_const) a b

theorem D2_euler (hu : ContDiffAt ℝ 3 u x) (a : E n) :
    D2 (euler u) x a a = D3 u x x a a + 2 * D2 u x a a := by
  have he : fderiv ℝ (fun y : E n => y) = fun _ => ContinuousLinearMap.id ℝ (E n) :=
    funext fun _ => fderiv_id
  simpa [euler,D2V,he,two_mul] using!
    D2_field hu (show ContDiffAt ℝ 2 (fun y : E n => y) x from contDiffAt_id) a a

theorem D_euler (hu : ContDiffAt ℝ 2 u x) (a : E n) :
    fderiv ℝ (euler u) x a = fderiv ℝ u x a + D2 u x a x := by
  simpa [euler] using! D_field hu (show DifferentiableAt ℝ (fun y : E n => y) x from
    differentiableAt_id) a

theorem D_directional (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    fderiv ℝ (directional a u) x b = D2 u x b a := D_direction hu a b

theorem tangentialLap_directional (R : ℝ) (hu : ContDiffAt ℝ 3 u x) (a : E n) :
    tangentialLap R (directional a u) x =
      (∑ i : Fin n, D3 u x a (e i) (e i)) - D3 u x a (outward R x) (outward R x) -
        ((n:ℝ)-1)/R * D2 u x (outward R x) a := by
  simp only [tangentialLap,lap,D2_directional hu,D_directional (cd3_to2 hu)]

theorem tangentialLap_weighted (R : ℝ) (hu : ContDiffAt ℝ 3 u x) (b : E n) :
    ∑ i : Fin n, b i * tangentialLap R (directional (e i) u) x =
      tangentialLap R (directional b u) x := by
  let L : E n →ₗ[ℝ] ℝ := {
    toFun := fun a => tangentialLap R (directional a u) x
    map_add' := by
      intro a b
      simp [tangentialLap_directional R hu,Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro c a
      simp [tangentialLap_directional R hu,← Finset.mul_sum]
      ring }
  have he := congrArg L (coordinate_sum b)
  rw [map_sum] at he
  simpa only [map_smul,smul_eq_mul] using! he

theorem tangentialLap_euler (R : ℝ) (hu : ContDiffAt ℝ 3 u x) :
    tangentialLap R (euler u) x = tangentialLap R (directional x u) x +
      2 * tangentialLap R u x + ((n:ℝ)-1)/R * fderiv ℝ u x (outward R x) := by
  rw [tangentialLap_directional R hu]
  simp only [tangentialLap,lap,D2_euler hu,D_euler (cd3_to2 hu),
    Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem tangentialLap_smul (R : ℝ) (hu : ContDiffAt ℝ 2 u x) (d : ℝ) :
    tangentialLap R (d • u) x = d * tangentialLap R u x := by
  simp [tangentialLap,lap,D2_smul hu,fderiv_const_smul (cd2_diff hu),← Finset.mul_sum]
  ring

theorem boundary_cancellation (hR : 0 < R) (hu : C3 R u) (hx : ‖x‖ = R) (d c N : ℝ) :
    T R (fun z => fderiv ℝ u z (d • z) - c * u z) x -
        P₃ R (fun z => d • z) N u x =
      (2*d-c) * tangentialLap R u x +
        d * (((n:ℝ)-1)/R + (N-1)*R) * fderiv ℝ u x (outward R x) + (N+c) * u x := by
  have hm := mem_disk.mpr hx.le
  have hd : C2 R (d • euler u) := fun _ hz => contDiffAt_const.smul (euler_c2 hu _ hz)
  have hc : C2 R (c • u) := fun _ hz => contDiffAt_const.smul (hu.c2 _ hz)
  have hg : (fun z => fderiv ℝ u z (d • z) - c * u z) = d • euler u - c • u := by
    funext z
    simp [euler]
  have hi : fderiv ℝ u x x = R * fderiv ℝ u x (outward R x) := by
    simp [outward,hR.ne']
  have hb : tangentialLap R (directional (d • x) u) x =
      d * tangentialLap R (directional x u) x := by
    simp [tangentialLap_directional R (hu x hm),← Finset.mul_sum]
    ring
  rw [hg,T,P₃,tangentialLap_sub hd hc hm,tangentialLap_smul R (euler_c2 hu x hm),
    tangentialLap_smul R (hu.c2 _ hm),tangentialLap_euler R (hu _ hm),
    tangentialLap_weighted R (hu _ hm),hb]
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,euler,map_smul,hi]
  ring

theorem cap_boundary_cancellation (hR : 0 < R) (hu : C3 R u) (hx : ‖x‖ = R) (θ N : ℝ) :
    T R (fun z => fderiv ℝ u z ((Real.sin θ)⁻¹ • z) - Real.cot θ * u z) x -
        P₃ R (fun z => (Real.sin θ)⁻¹ • z) N u x =
      (2*(Real.sin θ)⁻¹ - Real.cot θ) * tangentialLap R u x +
        (Real.sin θ)⁻¹ * (((n:ℝ)-1)/R + (N-1)*R) * fderiv ℝ u x (outward R x) +
        (N + Real.cot θ) * u x :=
  boundary_cancellation hR hu hx _ _ _

end CapillaryLp.DiskSpace.LLN
