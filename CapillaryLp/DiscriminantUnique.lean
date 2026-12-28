import CapillaryLp.SphericalMixed
import CapillaryLp.Polarization

/-! # The unique polarization of the determinant on symmetric matrices -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}


open Matrix Function

abbrev SymmetricMatrix (n : ℕ) := {B : Mat n // B.IsHermitian}

def matrixCombination (A B : SymmetricMatrix n) (s t : ℝ) : SymmetricMatrix n :=
  ⟨s • A.val + t • B.val,(A.property.smul (by simp [IsSelfAdjoint])).add
    (B.property.smul (by simp [IsSelfAdjoint]))⟩

structure PolarizesDet (Q : (Fin n → SymmetricMatrix n) → ℝ) : Prop where
  symmetric : ∀ X (σ : Equiv.Perm (Fin n)), Q (X ∘ σ) = Q X
  multilinear : ∀ X i A B s t, Q (update X i (matrixCombination A B s t)) =
    s * Q (update X i A) + t * Q (update X i B)
  diagonal : ∀ A : SymmetricMatrix n, Q (fun _ => A) = A.val.det

def symmetricDiscriminant (X : Fin n → SymmetricMatrix n) :=
  mixedDiscriminant (fun i => (X i).val)

theorem symmetricDiscriminant_polarizes (n : ℕ) :
    PolarizesDet (symmetricDiscriminant (n:=n)) where
  symmetric X σ := mixedDiscriminant_comp_perm (fun i => (X i).val) σ
  multilinear X i A B s t := by
    have hu (C : SymmetricMatrix n) :
        (fun j => (update X i C j).val) = update (fun j => (X j).val) i C.val := by
      funext j
      by_cases h : j = i <;> simp [h]
    unfold symmetricDiscriminant
    simp only [hu]
    exact mixedDiscriminant_update_linear _ _ _ _ _ _
  diagonal A := mixedDiscriminant_const _

theorem PolarizesDet.unique {Q P : (Fin n → SymmetricMatrix n) → ℝ}
    (hQ : PolarizesDet Q) (hP : PolarizesDet P) : Q = P := by
  funext X
  apply sub_eq_zero.mp
  refine polarize (n:=n) (⟨0,isHermitian_zero⟩ : SymmetricMatrix n)
    (fun A B t _ => matrixCombination A B 1 t)
    (F:=fun Z => Q Z - P Z) ?_ ?_ ?_ X
  · intro Z σ
    rw [hQ.symmetric,hP.symmetric]
  · intro A B t _ Z i
    rw [hQ.multilinear,hP.multilinear]
    ring
  · intro A
    rw [hQ.diagonal,hP.diagonal,sub_self]

theorem determinant_polarization (n : ℕ) :
    ∃! Q : (Fin n → SymmetricMatrix n) → ℝ, PolarizesDet Q :=
  ⟨symmetricDiscriminant,symmetricDiscriminant_polarizes n,fun _ h =>
    h.unique (symmetricDiscriminant_polarizes n)⟩


end CapillaryLp

