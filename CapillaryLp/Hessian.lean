import CapillaryLp.Calculus
import PaperLib.LinearAlgebra.Matrix.SymmetricEigenPoly

/-! # The matrix of the derivative of the gradient -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix

abbrev Hess (u : E n → ℝ) (x : E n) := Matrix.hessianMatrix u x
abbrev e (i : Fin n) : E n := EuclideanSpace.single i 1

theorem Hess_apply (u : E n → ℝ) (x : E n) (i j : Fin n) :
    Hess u x i j = D2 u x (e i) (e j) := rfl

theorem Hess_add (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    Hess (u+v) x = Hess u x + Hess v x := by
  ext i j
  rw [Matrix.add_apply,Hess_apply,Hess_apply,Hess_apply,D2_add hu hv]
  rfl

theorem Hess_smul (hu : ContDiffAt ℝ 2 u x) (a : ℝ) :
    Hess (a • u) x = a • Hess u x := by
  ext i j
  rw [Matrix.smul_apply,Hess_apply,Hess_apply,D2_smul hu a]
  rfl

@[simp] theorem Hess_model (R : ℝ) (x : E n) : Hess (model R) x = Hess w x := by
  ext i j
  rw [Hess_apply,Hess_apply,D2_model]

theorem Hess_toMatrix (hu : ContDiffAt ℝ 2 u x) :
    LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ (gradient u) x).toLinearMap =
        Hess u x := by
  ext i j
  rw [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply,OrthonormalBasis.coe_toBasis,
    EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, real_inner_comm,grad_pair hu,Hess_apply]
  exact (hu.isSymmSndFDerivAt (by simp)).eq _ _

theorem Hess_mulVec (hu : ContDiffAt ℝ 2 u x) (a : E n) :
    (Hess u x).mulVec a.ofLp = (fderiv ℝ (gradient u) x a).ofLp := by
  have h := LinearMap.toMatrix_mulVec_repr
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    (fderiv ℝ (gradient u) x).toLinearMap a
  rw [Hess_toMatrix hu] at h
  have hrep (z : E n) : ⇑((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.repr z) = z.ofLp :=
    funext fun _ => by rw [OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
  rw [hrep,hrep] at h
  exact h

theorem Hess_pair (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    b.ofLp ⬝ᵥ (Hess u x).mulVec a.ofLp = D2 u x a b := by
  rw [Hess_mulVec hu a, ← grad_pair hu, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

theorem Hess_pos (hu : ContDiffAt ℝ 2 u x) (hp : ∀ a : E n, a ≠ 0 → 0 < D2 u x a a) :
    (Hess u x).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_hessianMatrix hu) ?_
  intro a ha
  have ht := hp (WithLp.toLp 2 a) (by simpa)
  rw [← Hess_pair hu] at ht
  simpa only [star_trivial, WithLp.ofLp_toLp] using ht

theorem Cap.Hess_posDef (hu : Cap R u) (hx : x ∈ disk n R) : (Hess u x).PosDef :=
  Hess_pos (hu.reg _ hx) (hu.pos _ hx)

theorem Hess_w_pos (x : E n) : (Hess w x).PosDef :=
  Hess_pos (w_smooth.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).contDiffAt
    (fun a h => D2_w_pos _ h)

theorem C2.Hess_cont (hu : C2 R u) : ContinuousOn (Hess u) (disk n R) := by
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  have h : ContinuousOn (D2 u) (disk n R) := fun z hz =>
    (((hu z hz).fderiv_right (m := 1) (by norm_num)).fderiv_right
      (m := 0) (by simp)).continuousAt.continuousWithinAt
  exact (h.clm_apply (continuousOn_const (c := e i))).clm_apply (continuousOn_const (c := e j))

end CapillaryLp

