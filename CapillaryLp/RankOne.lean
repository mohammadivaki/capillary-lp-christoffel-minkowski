import CapillaryLp.Pull
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Two determinant identities -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {z : E n}

def mat (L : E n →L[ℝ] E n) : Mat n :=
  Matrix.of fun i j => L (e j) i

theorem mat_mulVec (L : E n →L[ℝ] E n) (a : E n) :
    (mat L).mulVec a.ofLp = (L a).ofLp := by
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have he : mat L = LinearMap.toMatrix B B L.toLinearMap := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    simp [B,mat,e,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
  have h := LinearMap.toMatrix_mulVec_repr B B L.toLinearMap a
  have hrep (z : E n) : ⇑(B.repr z) = z.ofLp :=
    funext fun _ => by rw [show B = _ from rfl,OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr]
  rw [hrep,hrep,← he] at h
  exact h

theorem det_rank_one (x z : E n) (c : ℝ) :
    (1 + c • vecMulVec z.ofLp x.ofLp).det = 1 + c * ⟪x,z⟫ := by
  rw [← smul_vecMulVec,vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul,smul_eq_mul,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,dotProduct_comm]

theorem rank_one_apply (x z : E n) (c : ℝ) (i j : Fin n) :
    (1 + c • vecMulVec z.ofLp x.ofLp) i j = e j i + c * (z i * x j) := by
  simp [Matrix.one_apply,vecMulVec,e]

theorem Hess_w_rank_one (x : E n) :
    Hess w x = (w x)⁻¹ • (1 + (-(w x^2)⁻¹) • vecMulVec x.ofLp x.ofLp) := by
  ext i j
  rw [Hess_apply,D2_w,Matrix.smul_apply,rank_one_apply,smul_eq_mul]
  have h : ⟪x,e i⟫ = x i := by simp [e,EuclideanSpace.inner_single_right]
  have h' : ⟪x,e j⟫ = x j := by simp [e,EuclideanSpace.inner_single_right]
  have hi : ⟪e i,e j⟫ = e j i := by rw [real_inner_comm]; simp [e,EuclideanSpace.inner_single_right]
  rw [h,h',hi]
  have := w_pos x
  field_simp
  ring

theorem det_Hess_w (x : E n) : (Hess w x).det = (w x ^ (n + 2))⁻¹ := by
  rw [Hess_w_rank_one,det_smul,Fintype.card_fin,det_rank_one,real_inner_self_eq_norm_sq,
    pow_add,inv_pow]
  have := w_pos x
  field_simp
  linarith only [w_sq x]

theorem D_recenter (h : factor x z ≠ 0) (a : E n) :
    fderiv ℝ (recenter x) z a =
      (factor x z)⁻¹ • (a + (⟪x,a⟫ / (factor x z * w x ^ 2)) • z) := by
  have hf := (factor_cd (m := 1) x z).differentiableAt one_ne_zero
  have hi := (hasFDerivAt_inv h).comp z hf.hasFDerivAt
  have hd := (hi.smul (hasFDerivAt_id (𝕜 := ℝ) z)).const_add x
  rw [show fderiv ℝ (recenter x) z = _ from hd.fderiv]
  simp [D_factor,tilt_eq,smul_add,smul_smul]
  ring_nf
  simp

theorem mat_recenter (h : factor x z ≠ 0) : mat (fderiv ℝ (recenter x) z) =
    (factor x z)⁻¹ • (1 + (factor x z * w x ^ 2)⁻¹ • vecMulVec z.ofLp x.ofLp) := by
  ext i j
  rw [mat,of_apply,D_recenter h,Matrix.smul_apply,rank_one_apply]
  have he : ⟪x,e j⟫ = x j := by simp [e,EuclideanSpace.inner_single_right]
  rw [he]
  simp [div_eq_mul_inv]
  split <;> ring

theorem det_recenter (h : factor x z ≠ 0) :
    (mat (fderiv ℝ (recenter x) z)).det = (factor x z ^ (n+1))⁻¹ := by
  rw [mat_recenter h,det_smul,Fintype.card_fin,det_rank_one,pow_succ,inv_pow]
  have := w_pos x
  have he : factor x z * w x^2 = w x ^ 2 - ⟪x,z⟫ := by
    rw [factor,tilt_eq]
    field_simp
    ring
  field_simp
  rw [pow_succ (factor x z) n]
  have he' : factor x z * w x ^ 2 + ⟪x,z⟫ = w x^2 := by linarith only [he]
  rw [he']
  ring

end CapillaryLp

