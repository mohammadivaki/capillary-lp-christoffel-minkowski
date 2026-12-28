import CapillaryLp.PatchShape

/-! # The polynomial of the differential of a parallel hypersurface -/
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

namespace Wide

variable {a b z w₀ : E (n+1)} {c : ℝ} {D : Set (E (n+1))}

open Steiner

variable {Z : E n → E (n+1)}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {L N : E n →L[ℝ] E (n+1)} {j : ℕ}

namespace NormalPatch

theorem det_shape (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) (t : ℝ) :
    (1 + t • patchShape Y Z x : Module.End ℝ (E n)).det =
      (firstForm Y x + t • secondForm Y Z x).det / (firstForm Y x).det := by
  let B := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have he : LinearMap.toMatrix B B (patchShape Y Z x) =
      (firstForm Y x)⁻¹ * secondForm Y Z x := by
    rw [patchShape,Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact LinearMap.toMatrix_toLin _ _ _
  rw [← LinearMap.det_toMatrix B,map_add,map_smul,he,LinearMap.toMatrix_one]
  have hi := isUnit_iff_ne_zero.mpr (h.first_pos hx).det_pos.ne'
  rw [show (1:Mat n) + t • ((firstForm Y x)⁻¹ * secondForm Y Z x) =
      (firstForm Y x)⁻¹ * (firstForm Y x + t • secondForm Y Z x) by
        rw [Matrix.mul_add,Matrix.mul_smul,Matrix.nonsing_inv_mul _ hi],
    Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,div_eq_inv_mul]

theorem det_shape_pos (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) (ht : 0 ≤ t) :
    0 < (1 + t • patchShape Y Z x : Module.End ℝ (E n)).det := by
  rw [h.det_shape hx]
  exact div_pos ((h.first_pos hx).add_posSemidef ((h.second_pos hx).posSemidef.smul ht)).det_pos
    (h.first_pos hx).det_pos

theorem det_expansion (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) (t : ℝ) :
    (1 + t • patchShape Y Z x : Module.End ℝ (E n)).det =
      ∑ j ∈ Finset.range (n+1), (principalCurvatures Γ ν (Y x)).esymm j * t^j := by
  rw [h.det_shape hx,det_binomial,Finset.sum_div]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h.principal_esymm hx (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]
  ring


end NormalPatch

end Wide

end CapillaryLp

