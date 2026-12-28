import CapillaryLp.LocalSecondForm
import CapillaryLp.MatrixAction
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # The shape operator in Gauss coordinates and in local parametrizations -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

variable {Y : E n → E (n+1)}

open scoped Pointwise

variable {r t : ℝ} {W : Set (E (n+1))}

variable {j : ℕ} {L : Module.End ℝ (E n)}

/-- In local coordinates the shape operator is the unique L with DX L = Dν. -/
def SurfaceChart.IsShape (C : SurfaceChart Γ ν q) (L : Module.End ℝ (E n)) :=
  ∀ a, fderiv ℝ C.X C.center (L a) = fderiv ℝ C.N C.center a

theorem SurfaceChart.IsShape.unique {C : SurfaceChart Γ ν q} {L' : Module.End ℝ (E n)}
    (h : C.IsShape L) (h' : C.IsShape L') : L = L' := by
  ext1 a
  exact C.inj_X ((h a).trans (h' a).symm)

def shapeGauss (u : E n → ℝ) (x : E n) : Module.End ℝ (E n) :=
  Matrix.toEuclideanLin ((Hess u x)⁻¹ * Hess w x)

theorem position_shape (hu : Cap R u) (hx : x ∈ disk n R) (a : E n) :
    fderiv ℝ (position u) x (shapeGauss u x a) = fderiv ℝ direction x a := by
  have he : fderiv ℝ (gradient u) x (shapeGauss u x a) = fderiv ℝ (gradient w) x a := by
    apply ext_inner_right ℝ
    intro b
    rw [grad_pair (hu.reg _ hx),grad_pair (w_cd2 x),← form_Hess (hu.reg _ hx),
      ← form_Hess (w_cd2 x),← inner_act,← inner_act]
    change ⟪act (Hess u x) (act ((Hess u x)⁻¹ * Hess w x) a),b⟫ = _
    rw [← act_mul,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (hu.Hess_posDef hx).det_pos.ne'),Matrix.one_mul]
  have hn : (direction : E n → E (n+1)) = position w := by
    funext y
    rw [direction,normal_eq_point]
    rfl
  rw [hn]
  change (fderiv ℝ (position u) x).toLinearMap _ = (fderiv ℝ (position w) x).toLinearMap _
  rw [D_position (hu.reg _ hx),D_position (w_cd2 x),LinearMap.comp_apply,LinearMap.comp_apply]
  exact congrArg (tangentGraph x) he

theorem shapeGauss_charpoly (hu : Cap R u) (hx : x ∈ disk n R) :
    (shapeGauss u x).charpoly = (raised (Hess u x) (Hess w x)).charpoly := by
  rw [raised_charpoly (hu.Hess_posDef hx),shapeGauss,Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.charpoly_toLin]

theorem SurfaceChart.shape_exists (C : SurfaceChart Γ ν (position u x))
    (hR : 0 < R) (hu : Cap R u) (hx : x ∈ disk n R)
    (hm : MapsTo (position u) (disk n R) Γ)
    (hn : ∀ y ∈ disk n R, ν (position u y) = direction y) :
    ∃ B : E n ≃ₗ[ℝ] E n, C.IsShape (B.conj (shapeGauss u x)) := by
  obtain ⟨B,hB⟩ := C.transition hR hx (position_diff (hu.reg _ hx)) hm hn
  refine ⟨B,fun b => ?_⟩
  obtain ⟨a,rfl⟩ := B.surjective b
  change fderiv ℝ C.X C.center (B (shapeGauss u x (B.symm (B a)))) = _
  rw [B.symm_apply_apply,(hB _).1,(hB _).2,position_shape hu hx]

theorem SurfaceChart.shape_charpoly {C : SurfaceChart Γ ν (position u x)}
    (hc : C.IsShape L) (hR : 0 < R) (hu : Cap R u) (hx : x ∈ disk n R)
    (hm : MapsTo (position u) (disk n R) Γ)
    (hn : ∀ y ∈ disk n R, ν (position u y) = direction y) :
    L.charpoly = (raised (Hess u x) (Hess w x)).charpoly := by
  obtain ⟨B,hB⟩ := C.shape_exists hR hu hx hm hn
  rw [hc.unique hB,LinearEquiv.charpoly_conj,shapeGauss_charpoly hu hx]


end CapillaryLp

