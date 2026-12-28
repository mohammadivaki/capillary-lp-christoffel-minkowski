import CapillaryLp.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The standard horizontal and vertical coordinates in Euclidean space -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}


def appendHeight (z : WithLp 2 (Space n)) : E (n+1) :=
  WithLp.toLp 2 (Fin.snoc (α:=fun _ => ℝ) (fun i => z.fst i) z.snd)

@[simp] theorem appendHeight_last (z : WithLp 2 (Space n)) :
    appendHeight z (Fin.last n) = z.snd := by simp [appendHeight]

@[simp] theorem appendHeight_castSucc (z : WithLp 2 (Space n)) (i : Fin n) :
    appendHeight z i.castSucc = z.fst i := by simp [appendHeight]

def straight (n : ℕ) : WithLp 2 (Space n) ≃ₗᵢ[ℝ] E (n+1) where
  toFun := appendHeight
  invFun y := WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin n => y i.castSucc),y (Fin.last n))
  left_inv z := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ (E n) ℝ).injective
    exact Prod.ext (PiLp.ext fun i => appendHeight_castSucc z i) (appendHeight_last z)
  right_inv y := by
    apply PiLp.ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact appendHeight_last _
    · exact appendHeight_castSucc _ j
  map_add' u v := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' t v := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  norm_map' z := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_castSucc,WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.norm_sq_eq]
    simp

def ambient (n : ℕ) : Space n ≃L[ℝ] E (n+1) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (E n) ℝ).symm.trans
    (straight n).toContinuousLinearEquiv

theorem ambient_last (z : Space n) : ambient n z (Fin.last n) = z.2 :=
  appendHeight_last (WithLp.toLp 2 z)

theorem ambient_castSucc (z : Space n) (i : Fin n) : ambient n z i.castSucc = z.1 i :=
  appendHeight_castSucc (WithLp.toLp 2 z) i


end CapillaryLp

