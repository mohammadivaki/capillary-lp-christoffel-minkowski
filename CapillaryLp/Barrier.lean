import CapillaryLp.TestBound

/-! # The exponential barrier on an annulus -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {c a b : E n} {r A C : ℝ} {k : ℕ} {d : ℝ} {f ψ : E n → ℝ}

def gaussian (A : ℝ) (c x : E n) := Real.exp (-A * quad (x-c))

def barrier (A r : ℝ) (c x : E n) := gaussian A c x - Real.exp (-A * (r^2/2))

theorem gaussian_cd (A : ℝ) (c x : E n) : ContDiffAt ℝ 2 (gaussian A c) x :=
  (contDiffAt_const.mul ((quad_cd2 (x-c)).comp (f := fun z => z-c) x
    (contDiffAt_id.sub contDiffAt_const))).exp

theorem barrier_cd (A r : ℝ) (c x : E n) : ContDiffAt ℝ 2 (barrier A r c) x :=
  (gaussian_cd A c x).sub contDiffAt_const

theorem gaussian_pos (A : ℝ) (c x : E n) : 0 < gaussian A c x := Real.exp_pos _

theorem barrier_pos (hA : 0 < A) (hx : ‖x-c‖ < r) : 0 < barrier A r c x := by
  rw [barrier,gaussian,sub_pos,Real.exp_lt_exp,quad,real_inner_self_eq_norm_sq]
  apply mul_lt_mul_of_neg_left _ (neg_neg_of_pos hA)
  nlinarith [norm_nonneg (x-c)]

theorem barrier_zero (A : ℝ) (hx : ‖x-c‖ = r) : barrier A r c x = 0 := by
  rw [barrier,gaussian,quad,real_inner_self_eq_norm_sq,hx,one_div,inv_mul_eq_div,sub_self]

theorem D_gaussian (A : ℝ) (c x a : E n) :
    fderiv ℝ (gaussian A c) x a = gaussian A c x * (-A * ⟪x-c,a⟫) := by
  have hd : HasFDerivAt (fun z => z-c) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const c
  have he := ((cd2_diff (quad_cd2 (x-c))).hasFDerivAt.comp x hd).const_smul (-A)
  have he' : fderiv ℝ (gaussian A c) x = _ := he.exp.fderiv
  rw [he']
  simp [gaussian,← inner_gradient_left,quad_grad]

theorem gradient_barrier (A r : ℝ) (c : E n) :
    gradient (barrier A r c) = fun y => (-A) • (gaussian A c y • (y-c)) := by
  funext y
  apply ext_inner_right ℝ
  intro b
  rw [inner_gradient_left,show fderiv ℝ (barrier A r c) y = _ from
    ((cd2_diff (gaussian_cd A c y)).hasFDerivAt.sub_const (Real.exp (-A*(r^2/2)))).fderiv,
    D_gaussian,real_inner_smul_left,real_inner_smul_left]
  ring

theorem norm_gradient_barrier (hA : 0 < A) (r : ℝ) (c x : E n) :
    ‖gradient (barrier A r c) x‖ = A * (gaussian A c x * ‖x-c‖) := by
  rw [gradient_barrier,norm_smul,norm_smul,norm_neg,Real.norm_of_nonneg hA.le,
    Real.norm_of_nonneg (gaussian_pos A c x).le]

theorem Hess_barrier (A r : ℝ) (c x : E n) :
    Hess (barrier A r c) x = gaussian A c x • (A^2 • outer (x-c) (x-c) - A • (1:Mat n)) := by
  apply form_ext
  intro b e
  have hd : HasFDerivAt (fun z => z-c) (ContinuousLinearMap.id ℝ _) x :=
    (hasFDerivAt_id x).sub_const c
  have he : fderiv ℝ (fun y => (-A) • (gaussian A c y • (y-c))) x = _ :=
    (((cd2_diff (gaussian_cd A c x)).hasFDerivAt.smul hd).const_smul (-A)).fderiv
  rw [form_Hess (barrier_cd A r c x),← grad_pair (barrier_cd A r c x),gradient_barrier,he,
    form_smul,form_sub,form_smul,form_smul,form_one,outer_form]
  simp [real_inner_smul_left,inner_add_left,D_gaussian]
  ring


end CapillaryLp

