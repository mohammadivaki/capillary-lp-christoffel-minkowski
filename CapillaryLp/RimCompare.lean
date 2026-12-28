import CapillaryLp.RimNull
import CapillaryLp.Touch

/-! # The largest principal radius at the boundary -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {A : ℝ} {a : E n}

theorem w_radial_cross (x b : E n) (hb : ⟪x,b⟫ = 0) : D3 w x x b x = 0 := by
  have hd := fderiv_line (D2_diff_pair (w_cd3 x) b x) x
  rw [D_pair (w_cd3 x)] at hd
  refine hd.unique ((hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => ?_))
  change D2 w (x + t • x) b x = 0
  rw [D2_w,inner_add_left,real_inner_smul_left,hb,real_inner_comm x b,hb]
  ring

theorem D2_diff_model (hu : ContDiffAt ℝ 2 u x) (A R : ℝ) :
    D2 (A • model R - u) x = A • D2 w x - D2 u x := by
  have hc : ContDiffAt ℝ 2 (model R) x := (model_smooth _).contDiffAt.of_le (by simp)
  have hn : ContDiffAt ℝ 2 ((-1:ℝ) • u) x := contDiffAt_const.smul hu
  rw [sub_eq_add_neg,← neg_one_smul ℝ u,D2_add (show ContDiffAt ℝ 2 (A • model R) x from contDiffAt_const.smul hc) hn,
    D2_smul hc,D2_smul hu,D2_model,neg_one_smul,sub_eq_add_neg]

theorem D3_diff_model (hu : ContDiffAt ℝ 3 u x) (A R : ℝ) :
    D3 (A • model R - u) x = A • D3 w x - D3 u x := by
  have he : D2 (A • model R - u) =ᶠ[𝓝 x] A • D2 w - D2 u :=
    ((cd3_to2 hu).eventually (by simp)).mono fun _ hy => D2_diff_model hy A R
  have hw := (cd3_D2 (w_cd3 x)).differentiableAt one_ne_zero
  rw [D3,he.fderiv_eq,fderiv_sub (show DifferentiableAt ℝ (A • D2 w (n := n)) x from (differentiableAt_const A).smul hw)
    ((cd3_D2 hu).differentiableAt one_ne_zero),fderiv_const_smul hw]

structure MaxRadius (R A : ℝ) (u : E n → ℝ) (x a : E n) : Prop where
  pos : 0 < A
  mem : x ∈ disk n R
  unit : ‖a‖ = 1
  bound : ∀ y ∈ disk n R, ∀ b, D2 u y b b ≤ A * D2 w y b b
  eq : D2 u x a a = A * D2 w x a a

namespace MaxRadius

theorem comparison (hm : MaxRadius R A u x a) (hu : Cap R u) (hc : C3 R u) :
    ConvexRobin R (A • model R - u) where
  reg := fun y hy => (contDiffAt_const.smul
    ((model_smooth _).contDiffAt.of_le (by simp))).sub (hc y hy)
  robin := ((model_cap n R).smul hm.pos).robin_sub hu
  nn := fun y hy b => by
    rw [D2_diff_model (hu.reg _ hy)]
    exact sub_nonneg.mpr (hm.bound _ hy b)

theorem radial (hm : MaxRadius R A u x a) (hR : 0 < R) (hu : Cap R u) (hc : C3 R u)
    (hx : ‖x‖ = R) : D2 u x x x = A * D2 w x x x := by
  have ha := norm_pos_iff.mp (by rw [hm.unit]; norm_num : 0 < ‖a‖)
  have he : D2 (A • model R - u) x a a = 0 := by
    rw [D2_diff_model (hu.reg _ hm.mem)]
    exact sub_eq_zero.mpr hm.eq.symm
  have h := (hm.comparison hu hc).radial_null hR hx ha he
  rw [D2_diff_model (hu.reg _ hm.mem)] at h
  exact (sub_eq_zero.mp h).symm

theorem D3_lower (hm : MaxRadius R A u x a) (hR : 0 < R) (hu : Cap R u) (hc : C3 R u)
    (hx : ‖x‖ = R) (b : E n) :
    A / w x^2 * D2 w x b b ≤ D3 u x x b b + 4 * D2 u x b b := by
  have he : D2 (A • model R - u) x x x = 0 := by
    rw [D2_diff_model (hu.reg _ hm.mem)]
    exact sub_eq_zero.mpr (hm.radial hR hu hc hx).symm
  have hd := (hm.comparison hu hc).derivative_upper hR hx he x
  have h0 := hc _ hm.mem
  rw [D3_diff_model h0,he] at hd
  change A * D3 w x x x x - D3 u x x x x ≤ -(0:ℝ) at hd
  have hp := form_nn (w_radial_lower x) x
  rw [form_add,form_smul,form_D_Hess (w_cd3 x),form_Hess (w_cd2 x)] at hp
  have hw := w_pos x
  have hw2 : 1 ≤ w x^2 := by rw [w_sq]; simp
  have hnr : 0 ≤ D2 w x x x := by rw [w_radial]; positivity
  have hr : A / w x^2 * D2 w x x x ≤ D3 u x x x x + 4 * D2 u x x x := by
    have hh := mul_le_mul_of_nonneg_right (div_le_self hm.pos.le hw2) hnr
    rw [hm.radial hR hu hc hx]
    linarith only [hh,hd,mul_nonneg hm.pos.le hp]
  obtain ⟨c,t,ht,rfl⟩ := split_radial hR hx b
  have hj := (hm.comparison hu hc).derivative_cross hR hx he ht
  rw [D3_diff_model h0] at hj
  change A * D3 w x x c x - D3 u x x c x = 0 at hj
  rw [w_radial_cross _ _ ht,mul_zero,zero_sub,neg_eq_zero] at hj
  have hh := w_cross _ _ ht
  have hcc : A / w x^2 * D2 w x c c = D3 u x x c c + D2 u x c c := by
    rw [robin_tangent hR hc hu.robin hx ht,hm.radial hR hu hc hx,w_radial,hx,w_tangent x c ht]
    field_simp
    ring
  have hnn : 0 ≤ D2 u x c c := by
    rw [← form_Hess (hu.reg _ hm.mem)]
    exact form_nn (hu.Hess_posDef hm.mem).posSemidef c
  rw [split_bil hh (((w_reg n R).symm hm.mem _ _).trans hh),
    split_bil hj ((D3_right h0 _ _ _).trans hj),split_D2 hR hu.reg hu.robin hx ht]
  linarith only [hcc,hnn,mul_le_mul_of_nonneg_left hr (sq_nonneg t)]

theorem rim_order (hm : MaxRadius R A u x a) (hR : 0 < R) (hu : Cap R u) (hc : C3 R u)
    (hx : ‖x‖ = R) :
    (fderiv ℝ (Hess u) x x + (4:ℝ) • Hess u x - (A / w x^2) • Hess w x).PosSemidef := by
  apply psd_form (((D_Hess_symm (hc _ hm.mem) _).add
    ((hu.Hess_posDef hm.mem).smul (by norm_num : (0:ℝ) < 4)).isHermitian).sub
      ((Hess_w_pos x).smul (div_pos hm.pos (pow_pos (w_pos _) _))).isHermitian)
  intro b
  rw [form_sub,form_smul,form_add,form_smul,form_D_Hess (hc _ hm.mem),
    form_Hess (hu.reg _ hm.mem),form_Hess (w_cd2 x)]
  exact sub_nonneg.mpr (hm.D3_lower hR hu hc hx b)

end MaxRadius

end CapillaryLp

