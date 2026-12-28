import CapillaryLp.EulerMap
import CapillaryLp.Quadratic
import CapillaryLp.Area

/-! # Even polynomials satisfying the homogeneous Robin condition -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}


def parabola (R : ℝ) (x : E n) := quad x + R^2 / 2

theorem parabola_Hess (R : ℝ) (x : E n) : Hess (parabola R) x = 1 := by
  have he : fderiv ℝ (parabola (n := n) R) = fderiv ℝ quad :=
    funext fun y => ((cd2_diff (quad_cd2 y)).hasFDerivAt.add_const (R^2/2)).fderiv
  rw [← quad_Hess x]
  ext i j
  rw [Hess_apply,Hess_apply,D2,D2,he]

theorem parabola_pos (n : ℕ) (hR : 0 < R) : Positive R (parabola (n := n) R) := by
  intro x _
  rw [parabola,quad,real_inner_self_eq_norm_sq]
  positivity

theorem parabola_cap (n : ℕ) (R : ℝ) : Cap R (parabola (n := n) R) where
  reg := fun _ _ => (quad_cd2 _).add contDiffAt_const
  pos := by
    intro x hx a ha
    rw [← form_Hess (show ContDiffAt ℝ 2 (parabola R) x from
      (quad_cd2 x).add contDiffAt_const),parabola_Hess,form_one,real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr ha)
  robin := by
    intro x hx
    rw [show fderiv ℝ (parabola R) x = fderiv ℝ quad x from
      ((cd2_diff (quad_cd2 x)).hasFDerivAt.add_const (R^2/2)).fderiv,← inner_gradient_left,
      quad_grad,id_eq,parabola,quad,real_inner_self_eq_norm_sq,hx]
    ring

namespace PolynomialData

variable {m : ℕ}

theorem quad_hom (n : ℕ) : quad ∈ hom n 2 := by
  refine ⟨quad_smooth n,fun t x => ?_⟩
  rw [quad,quad,real_inner_smul_left,real_inner_smul_right]
  ring

def weight (R : ℝ) (x : E n) := 2 * quad x - R^2

theorem weight_eq (R : ℝ) (x : E n) : weight R x = ‖x‖^2 - R^2 := by
  rw [weight,quad,real_inner_self_eq_norm_sq]
  ring

theorem weight_mem (R : ℝ) (hu : u ∈ evenPoly n m) : weight R * u ∈ evenPoly n (m+1) := by
  apply even_ind (P := fun f => weight R * f ∈ evenPoly n (m+1)) hu
  · intro j hj f hf
    have hh : quad * f ∈ hom n (2*(j+1)) := by
      rw [show 2*(j+1) = 2+2*j by omega]
      exact hom_mul (quad_hom n) hf
    rw [show weight R * f = (2:ℝ) • (quad * f) - (R^2) • f by
      funext x; simp [weight]; ring]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hom_evenPoly hh (by omega)))
      (Submodule.smul_mem _ _ (hom_evenPoly hf (by omega)))
  · rw [mul_zero]
    exact Submodule.zero_mem _
  · intro f g hf hg
    rw [mul_add]
    exact Submodule.add_mem _ hf hg

def weightL (n m : ℕ) (R : ℝ) : evenPoly n m →ₗ[ℝ] evenPoly n (m+1) where
  toFun f := ⟨weight R * f.val,weight_mem R f.property⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' t f := by
    apply Subtype.ext
    exact mul_smul_comm _ _ _

def solveHeight (n m : ℕ) (R : ℝ) : evenPoly n m →ₗ[ℝ] evenPoly n (m+1) :=
  (eulerEquiv n (m+1)).symm.toLinearMap.comp (weightL n m R)

theorem solveHeight_eq (R : ℝ) (f : evenPoly n m) :
    height (solveHeight n m R f).val = weight R * f.val :=
  congrArg Subtype.val ((eulerEquiv n (m+1)).apply_symm_apply (weightL n m R f))

theorem solveHeight_robin (R : ℝ) (f : evenPoly n m) :
    Robin R (solveHeight n m R f).val := by
  intro x hx
  have he := congrFun (solveHeight_eq R f) x
  rw [height,Pi.mul_apply,weight_eq,hx,sub_self,zero_mul] at he
  exact (sub_eq_zero.mp he).symm

end PolynomialData


end CapillaryLp

