import CapillaryLp.PatchMatrix
import CapillaryLp.Jacobian

/-! # The volume of a tangent frame completed by the unit normal -/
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

open LinearMap

variable {L N : E n →ₗ[ℝ] E (n+1)} {j : ℕ}

def frame (L : E n →ₗ[ℝ] E (n+1)) (d : E (n+1)) : Module.End ℝ (E (n+1)) :=
  (L.coprod (LinearMap.toSpanSingleton ℝ _ d)).comp (ambient n).symm.toLinearEquiv.toLinearMap

theorem frame_apply (L : E n →ₗ[ℝ] E (n+1)) (d : E (n+1)) (p : Space n) :
    frame L d (ambient n p) = L p.1 + p.2 • d := by
  simp [frame]

theorem frame_gram (hd : ‖d‖ = 1) (hl : ∀ a, ⟪L a,d⟫ = 0) :
    LinearMap.adjoint (frame L d) ∘ₗ frame L d =
      (ambient n).toLinearEquiv.toLinearMap ∘ₗ
      ((LinearMap.adjoint L ∘ₗ L).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) ∘ₗ
      (ambient n).toLinearEquiv.symm.toLinearMap := by
  ext1 q
  obtain ⟨p,rfl⟩ := (ambient n).surjective q
  apply ext_inner_right ℝ
  intro z
  obtain ⟨u,rfl⟩ := (ambient n).surjective z
  change ⟪LinearMap.adjoint (frame L d) (frame L d (ambient n p)),ambient n u⟫ =
    ⟪ambient n (((LinearMap.adjoint L ∘ₗ L).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ))
      ((ambient n).symm (ambient n p))),ambient n u⟫
  rw [LinearMap.adjoint_inner_left,frame_apply,frame_apply,ContinuousLinearEquiv.symm_apply_apply,
    prodMap_apply,ambient_inner,dot,comp_apply,id_apply]
  rw [inner_add_left,inner_add_right,inner_add_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_comm (L u.1) d,hl,hl,hd,LinearMap.adjoint_inner_left]
  ring

theorem frame_det (hd : ‖d‖ = 1) (hl : ∀ a, ⟪L a,d⟫ = 0) :
    |(frame L d).det| = L.normDet := by
  rw [← LinearMap.normDet_eq_abs_det]
  apply (sq_eq_sq₀ (normDet_nonneg _) (normDet_nonneg _)).mp
  have he := (frame L d).normDet_sq
  rw [frame_gram hd hl,LinearMap.det_conj,LinearMap.det_prodMap,LinearMap.det_id,mul_one,
    ← L.normDet_sq] at he
  exact he

theorem pairMatrix_det (L : E n →L[ℝ] E (n+1)) :
    L.normDet ^ 2 = (pairMatrix L L).det := by
  let B := EuclideanSpace.basisFun (Fin n) ℝ
  have he := L.toLinearMap.normDet_sq_eq_det_gram B
  have hh : Matrix.gram ℝ (fun i => L (B i)) = pairMatrix L L := by
    ext i j
    rw [Matrix.gram_apply,pairMatrix_apply]
    simp [B,e]
  rw [← hh]
  exact he

theorem patch_density_cont (h : NormalPatch R Γ ν Y Z) :
    Continuous (fun x => (fderiv ℝ Y x).normDet) := by
  have he : (fun x => (fderiv ℝ Y x).normDet) = fun x => Real.sqrt (firstForm Y x).det := by
    funext x
    rw [firstForm,← pairMatrix_det,Real.sqrt_sq (LinearMap.normDet_nonneg _)]
  rw [he]
  exact h.first_cont.matrix_det.sqrt


end Wide

end CapillaryLp

