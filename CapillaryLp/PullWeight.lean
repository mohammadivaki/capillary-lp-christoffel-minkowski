import CapillaryLp.Pull
import CapillaryLp.Radial

/-! # The reference support in the new chart -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {z : E n}

theorem D2_bilin (B : Bil n) (c d : ℝ) (z a : E n) :
    D2 (fun p => c + d * B p p) z a a = 2 * d * B a a := by
  let L : Bil n := d • (B + B.flip)
  have he : fderiv ℝ (fun p => c + d * B p p) = L := by
    funext p
    have hp := (((B.hasFDerivAt.clm_apply (hasFDerivAt_id (𝕜 := ℝ) p)).const_smul d).const_add c).fderiv
    refine hp.trans ?_
    apply ContinuousLinearMap.ext
    intro b
    simp [L]
  rw [D2,he,L.hasFDerivAt.fderiv]
  simp [L]
  ring

theorem pull_w_Hess (h : 0 < factor x z) (b : E n) :
    pull x w z * D2 (pull x w) z b b + (fderiv ℝ (pull x w) z b)^2 =
      w x * D2 w x b b := by
  have he : (fun p => pull x w p * pull x w p) =ᶠ[𝓝 z]
      fun p => w x^2 + w x * D2 w x p p := by
    filter_upwards [(factor_cd (m := 1) x z).continuousAt.eventually_ne h.ne'] with p hp
    rw [← sq,pull_w_sq hp]
  have hc := pull_cd h.ne' (w_cd2 _)
  have hd : D2 (fun p => pull x w p * pull x w p) z b b =
      D2 (fun p => w x^2 + w x * D2 w x p p) z b b := by rw [show D2 _ z = _ from D2V_congr he]
  rw [D2_mul hc hc,D2_bilin] at hd
  linarith only [hd]

theorem pull_w_upper (h : 0 < factor x z) (b : E n) :
    D2 (pull x w) z b b ≤ w x * D2 w x b b / pull x w z := by
  rw [le_div_iff₀ ((w_pos x).trans_le (le_pull_w h))]
  linarith only [pull_w_Hess h b,sq_nonneg (fderiv ℝ (pull x w) z b)]

theorem pull_w_order (h : 0 < factor x z) : (Hess w x - Hess (pull x w) z).PosSemidef := by
  have hc := pull_cd h.ne' (w_cd2 _)
  refine psd_form ((Hess_w_pos x).isHermitian.sub (isHermitian_hessianMatrix hc)) fun b => ?_
  rw [form_sub,form_Hess hc,form_Hess (w_cd2 x)]
  have he := le_pull_w h
  have hn : 0 ≤ D2 w x b b := by
    rw [← form_Hess (w_cd2 x)]
    exact form_nn (Hess_w_pos x).posSemidef b
  refine sub_nonneg.mpr ((pull_w_upper h _).trans ((div_le_iff₀ ((w_pos x).trans_le he)).mpr ?_))
  rw [mul_comm (D2 w x b b)]
  exact mul_le_mul_of_nonneg_right he hn

theorem D2_div_stationary (hu : ContDiffAt ℝ 2 u x) (h : u x ≠ 0)
    (hd : fderiv ℝ u x = 0) (c : ℝ) (a b : E n) :
    D2 (fun p => c / u p) x a b = -(c / u x^2) * D2 u x a b := by
  have he : (fun z => u z * (c / u z)) =ᶠ[𝓝 x] fun _ => c :=
    (hu.continuousAt.eventually_ne h).mono fun _ hz => mul_div_cancel₀ _ hz
  have hm : D2 (fun z => u z * (c / u z)) x = 0 := by
    refine (D2V_congr he).trans ?_
    simp [D2V]
  have hh : D2 (fun z => u z * (c / u z)) x a b = 0 := by rw [hm]; rfl
  rw [D2_mul hu (show ContDiffAt ℝ 2 (fun p => c / u p) x from contDiffAt_const.div hu h),hd] at hh
  simp at hh
  field_simp at hh ⊢
  linarith only [hh]

theorem Hess_pull_barrier (x : E n) (c : ℝ) :
    Hess (fun p => c / pull x w p) 0 = (-(c / w x^2)) • Hess w x := by
  have hc := pull_cd0 (w_cd2 x)
  ext i j
  rw [Hess_apply,Matrix.smul_apply,Hess_apply,D2_div_stationary hc (by
    rw [pull_zero]; exact (w_pos _).ne') (D_pull_w_zero x),pull_zero,D2_pull_zero (w_cd2 x)]
  rfl

end CapillaryLp

