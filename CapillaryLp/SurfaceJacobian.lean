import CapillaryLp.Exposed
import CapillaryLp.GradientImage
import CapillaryLp.Steiner
import TauCeti.MeasureTheory.Function.AreaFormula.Basic

/-! # The surface Jacobian of the inverse Gauss map -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

def tangentGraph (x : E n) : E n →ₗ[ℝ] E (n+1) :=
  (ambient n).toLinearEquiv.toLinearMap.comp
    (LinearMap.id.prod (-(innerSL ℝ x).toLinearMap))

theorem tangentGraph_apply (x v : E n) :
    tangentGraph x v = ambient n (v,-⟪x,v⟫) := rfl

theorem tangentGraph_det (x : E n) : (tangentGraph x).normDet = w x := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have he : Matrix.gram ℝ (fun i => tangentGraph x (b i)) =
      1 + Matrix.replicateCol Unit x.ofLp * Matrix.replicateRow Unit x.ofLp := by
    ext i j
    rw [Matrix.gram_apply,tangentGraph_apply,tangentGraph_apply,ambient_inner,dot]
    simp only [orthonormal_iff_ite.mp b.orthonormal i j]
    simp [b,EuclideanSpace.inner_single_right,Matrix.mul_apply,Matrix.one_apply]
  apply (sq_eq_sq₀ (LinearMap.normDet_nonneg _) (w_pos x).le).mp
  have hd := (tangentGraph x).normDet_sq_eq_det_gram b
  simp only [RCLike.ofReal_real_eq_id,id_eq] at hd
  rw [hd,he,Matrix.det_one_add_replicateCol_mul_replicateRow,w_sq,
    ← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
  simp

def position (u : E n → ℝ) (x : E n) := ambient n (point u x)

theorem position_diff (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (position u) x :=
  (ambient n).differentiableAt.comp x ((point_reg hu).differentiableAt one_ne_zero)

theorem D_position (hu : ContDiffAt ℝ 2 u x) :
    (fderiv ℝ (position u) x).toLinearMap =
      (tangentGraph x).comp (fderiv ℝ (gradient u) x).toLinearMap := by
  have hd := (ambient n).hasFDerivAt.comp x
    ((point_reg hu).differentiableAt one_ne_zero).hasFDerivAt
  change (fderiv ℝ (ambient n ∘ point u) x).toLinearMap = _
  rw [hd.fderiv]
  ext1 a
  change ambient n (fderiv ℝ (point u) x a) = tangentGraph x (fderiv ℝ (gradient u) x a)
  rw [tangentGraph_apply,D_point hu,real_inner_comm _ x,grad_pair hu]

theorem Cap.position_inj (hu : Cap R u) : InjOn (position u) (disk n R) :=
  fun _ hx _ hy he => hu.point_inj hx hy ((ambient n).injective he)

theorem Cap.position_immersion (hu : Cap R u) (hx : x ∈ disk n R) :
    Function.Injective (fderiv ℝ (position u) x) := by
  change Function.Injective (fderiv ℝ (position u) x).toLinearMap
  rw [D_position (hu.reg _ hx)]
  exact fun _ _ he => hu.grad_injective hx (congrArg Prod.fst ((ambient n).injective he))

theorem Cap.surface_jacobian (hu : Cap R u) (hx : x ∈ disk n R) :
    (fderiv ℝ (position u) x).normDet = areaDensity u x := by
  rw [D_position (hu.reg _ hx),LinearMap.normDet_comp_of_finrank_eq _ _ rfl,
    tangentGraph_det,LinearMap.normDet_eq_abs_det]
  change w x * |(fderiv ℝ (gradient u) x).det| = _
  rw [grad_det (hu.reg _ hx),abs_of_pos (hu.Hess_posDef hx).det_pos]
  rfl

end CapillaryLp

