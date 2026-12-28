import CapillaryLp.RankViscosity

/-! # The spherical differential operator in Theorem 5.1 -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp

variable {n k : ℕ} {R d : ℝ} {u f ψ : E n → ℝ} {x a b : E n}

namespace RankEquation

/-- The extension of σₖ^(1/k) to matrices of covariant tensors in the spherical chart. -/
def root (k : ℕ) (x : E n) (A : Mat n) : ℝ :=
  w x / recipSigma k x (w x • A)

def value (k : ℕ) (u : E n → ℝ) (x : E n) := root k x (tauMat (support u) x)

def linear (k : ℕ) (u : E n → ℝ) (x : E n) :=
  fderiv ℝ (root k x) (tauMat (support u) x)

theorem value_eq (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    value k u x = w x / powerRatio d f u x := by
  rw [value,root,tauMat_eq (support_cd2 (h.reg.c3.c2 _ hx)),lift_support,
    smul_inv_smul₀ (w_pos x).ne',h.eqn _ hx]

/-- The extension agrees with the k-th root of σₖ on every symmetric tensor
in the positive region of σₖ. -/
theorem root_eigen {A : Mat n} (hk : 1 ≤ k) (hkn : k ≤ n) (ha : A.IsHermitian)
    (hp : 0 < scaledSigma k x (w x • A)) :
    root k x A = Matrix.eigenEsymm (raised (gMat x) A) (raised_symm _ ha) k ^ (1/(k:ℝ)) := by
  have hw := w_pos x
  have hj : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have he : Matrix.eigenEsymm (raised (gMat x) A) (raised_symm _ ha) k =
      scaledSigma k x (w x • A) * w x ^ k := by
    rw [raised_esymm (gMat_pos x) ha hkn,gMat_eq,Matrix.det_smul,Fintype.card_fin,det_Hess_w,
      scaledSigma,flatMetric,md_smul_right hkn,md_smul k hkn,md_smul_right hkn,pow_add]
    simp only [inv_pow]
    rw [show w x ^ n = w x ^ k * w x ^ (n-k) by rw [← pow_add,Nat.add_sub_of_le hkn]]
    field_simp
  rw [he,root,recipSigma,neg_div,Real.rpow_neg hp.le,div_inv_eq_mul,
    Real.mul_rpow hp.le (by positivity),← Real.rpow_natCast_mul hw.le,
    mul_one_div_cancel hj.ne',Real.rpow_one,mul_comm]

theorem value_eigen (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    value k u x = (Matrix.eigenEsymm (raised (gMat x) (tauMat (support u) x))
      (raised_symm _ (tauMat_symm (support_cd2 (h.reg.c3.c2 _ hx)))) k) ^ (1/(k:ℝ)) := by
  apply root_eigen h.degree h.dim.le (tauMat_symm (support_cd2 (h.reg.c3.c2 _ hx)))
  rw [tauMat_eq (support_cd2 (h.reg.c3.c2 _ hx)),lift_support,smul_inv_smul₀ (w_pos x).ne']
  exact h.level _ hx

theorem value_pos (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    0 < value k u x := by
  rw [h.value_eigen hx,sigma_eigen (h.reg.c3.c2 _ hx) h.dim.le,← scaledSigma_eq h.dim.le]
  exact Real.rpow_pos_of_pos (mul_pos (h.level _ hx) (pow_pos (w_pos x) _)) _

private theorem root_derivative {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (g : X → ℝ) (r : ℝ) (A Y : X) (hg : DifferentiableAt ℝ g (r • A)) (hp : g (r • A) ≠ 0) :
    fderiv ℝ (fun Z => r / g (r • Z)) A Y = (r / g (r • A))^2 * (-(fderiv ℝ g (r • A) Y)) := by
  let L : X →L[ℝ] X := r • ContinuousLinearMap.id ℝ X
  have hd : HasFDerivAt (fun z => g (r • z)) ((fderiv ℝ g (r • A)).comp L) A :=
    hg.hasFDerivAt.comp A L.hasFDerivAt
  have hh := ((hasDerivAt_inv hp).comp_hasFDerivAt_of_eq A hd rfl).const_smul r
  simp only [div_eq_mul_inv]
  rw [show fderiv ℝ (fun Z => r * (g (r • Z))⁻¹) A = _ from hh.fderiv]
  change r * (-(g (r • A) ^ 2)⁻¹ * fderiv ℝ g (r • A) (r • Y)) = _
  rw [map_smul,smul_eq_mul]
  ring

theorem linear_eq (h : RankEquation R k d f u) (hx : x ∈ disk n R) (Y : Mat n) :
    linear k u x Y = value k u x ^ 2 * lin k x (Hess u x) Y := by
  let A := tauMat (support u) x
  have he : w x • A = Hess u x := by
    unfold A
    rw [tauMat_eq (support_cd2 (h.reg.c3.c2 _ hx)),lift_support,
      smul_inv_smul₀ (w_pos x).ne']
  have hp : recipSigma k x (w x • A) ≠ 0 := by
    rw [he,h.eqn _ hx]
    exact (h.rhs_pos hx).ne'
  have hg : DifferentiableAt ℝ (recipSigma k x) (w x • A) := by
    rw [he]
    exact (recipSigma_fixed (h.level _ hx)).differentiableAt (by simp)
  have hr := root_derivative _ _ _ Y hg hp
  rw [he] at hr
  rw [h.value_eq hx,← h.eqn _ hx]
  exact hr

/-- The matrix of the covariant Hessian in the affine chart. -/
def sphericalHessian (ψ : E n → ℝ) (x : E n) :=
  Matrix.of fun i j => covHess ψ x (e i) (e j)

theorem sphericalHessian_eq (ψ : E n → ℝ) (x : E n) :
    sphericalHessian ψ x = Hess ψ x + symOuter (drift x) (gradient ψ x) := by
  ext i j
  have he : symOuter (drift x) (gradient ψ x) i j =
      ⟪gradient ψ x,e j⟫ * ⟪drift x,e i⟫ + ⟪drift x,e j⟫ * ⟪gradient ψ x,e i⟫ := by
    simpa [form,e,Matrix.mulVec,dotProduct] using symOuter_form (drift x) (gradient ψ x) (e j) (e i)
  rw [sphericalHessian,Matrix.of_apply,Matrix.add_apply,Hess_apply,he,covHess,
    connection,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,inner_gradient_left,inner_gradient_left,
    drift,real_inner_smul_left,real_inner_smul_left,D_w,D_w]
  have hw := w_pos x
  field_simp
  ring

/-- Raising the differential of ψ with the spherical metric. -/
def sphericalGradient (ψ : E n → ℝ) (x : E n) :=
  w x ^ 2 • (gradient ψ x + ⟪x,gradient ψ x⟫ • x)

theorem gradient_pair (ψ : E n → ℝ) (x a : E n) :
    metric x (sphericalGradient ψ x) a = fderiv ℝ ψ x a := by
  rw [metric_eq,D2_w,sphericalGradient,real_inner_smul_left,real_inner_smul_right,
    inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,← inner_gradient_left]
  have hw := w_pos x
  field_simp
  rw [w_sq]
  ring

def rootNorm (x z : E n) := Real.sqrt (w x ^ 2 * (‖z‖^2 + ⟪x,z⟫^2))

theorem gradient_norm (ψ : E n → ℝ) (x : E n) :
    Real.sqrt (metric x (sphericalGradient ψ x) (sphericalGradient ψ x)) =
      rootNorm x (gradient ψ x) := by
  rw [gradient_pair,← inner_gradient_left,sphericalGradient,real_inner_smul_right,
    inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm x (gradient ψ x),rootNorm,pow_two ⟪x,gradient ψ x⟫]

end RankEquation

end CapillaryLp
