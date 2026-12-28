import CapillaryLp.Principal
import CapillaryLp.Bundle

/-! # Reflection of the principal part of the linearized equation -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

def matrixL (n : ℕ) : (E n →L[ℝ] E n) →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := mat
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

scoped instance matEndGroup : NormedAddCommGroup (Mat n →L[ℝ] Mat n) :=
  ContinuousLinearMap.toNormedAddCommGroup (E:=Mat n) (F:=Mat n) (σ₁₂:=RingHom.id ℝ)

scoped instance matEndSpace : NormedSpace ℝ (Mat n →L[ℝ] Mat n) :=
  ContinuousLinearMap.toNormedSpace (E:=Mat n) (F:=Mat n) (σ₁₂:=RingHom.id ℝ)

def matrixProd (n : ℕ) : Mat n →L[ℝ] Mat n →L[ℝ] Mat n :=
  (LinearMap.mk₂ ℝ (fun A B : Mat n => A * B)
    (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => smul_mul_assoc _ _ _)
    (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => mul_smul_comm _ _ _)).toContinuousBilinearMap

def matrixRev (n : ℕ) : Mat n →L[ℝ] Mat n →L[ℝ] Mat n :=
  (LinearMap.mk₂ ℝ (fun A B : Mat n => B * A)
    (fun _ _ _ => mul_add _ _ _) (fun _ _ _ => mul_smul_comm _ _ _)
    (fun _ _ _ => add_mul _ _ _) (fun _ _ _ => smul_mul_assoc _ _ _)).toContinuousBilinearMap

def matrixTrans (n : ℕ) : Mat n →L[ℝ] Mat n :=
  LinearMap.toContinuousLinearMap {
    toFun := Matrix.transpose
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

def conjugate (T : E n →L[ℝ] E n) : Mat n →L[ℝ] Mat n :=
  (matrixRev n) (mat T) ∘L matrixProd n (mat T)ᵀ

theorem conjugate_apply (T : E n →L[ℝ] E n) (A : Mat n) :
    conjugate T A = (mat T)ᵀ * A * mat T := rfl

theorem conjugate_cd (n : ℕ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (conjugate (n:=n)) :=
  ((matrixRev n).contDiff.comp (matrixL n).contDiff).clm_comp
    ((matrixProd n).contDiff.comp ((matrixTrans n).contDiff.comp (matrixL n).contDiff))

theorem form_conjugate (T : E n →L[ℝ] E n) (A : Mat n) (a b : E n) :
    form (conjugate T A) a b = form A (T a) (T b) := by
  rw [conjugate_apply,form,form,Matrix.mul_assoc,← mulVec_mulVec,dotProduct_transpose_mulVec,
    ← mulVec_mulVec,mat_mulVec,mat_mulVec,dotProduct_comm]

theorem mirror_one (hx : x ≠ 0) : conjugate (mirror x) 1 = 1 := by
  exact form_ext fun a b => by rw [form_conjugate,form_one,form_one,mirror_inner hx]

theorem mirror_det (hx : x ≠ 0) : (mat (mirror x)).det ^ 2 = 1 := by
  have he := congrArg Matrix.det (mirror_one hx)
  rwa [conjugate_apply,mul_one,det_mul,det_transpose,det_one,← sq] at he

theorem mirror_twice (hx : x ≠ 0) (A : Mat n) :
    conjugate (mirror x) (conjugate (mirror x) A) = A := by
  exact form_ext fun a b => by rw [form_conjugate,form_conjugate,mirror_inv hx,mirror_inv hx]

theorem mirror_self (hx : x ≠ 0) (a b : E n) : ⟪a,mirror x b⟫ = ⟪mirror x a,b⟫ := by
  simpa only [mirror_inv hx] using (mirror_inner hx (mirror x a) b)

theorem mirror_outer (hx : x ≠ 0) (a b : E n) :
    conjugate (mirror x) (CapillaryLp.outer a b) = CapillaryLp.outer (mirror x a) (mirror x b) :=
  form_ext fun _ _ => by rw [form_conjugate,outer_form,outer_form,mirror_self hx,mirror_self hx]

theorem slot_mirror (hx : x ≠ 0) (k : ℕ) (A P B : Mat n) :
    slot k (conjugate (mirror x) A) (conjugate (mirror x) P) (conjugate (mirror x) B) =
      slot k A P B := by
  by_cases hn : 0 < n
  · rw [slot_apply hn,slot_apply hn]
    let T := mat (mirror x)
    have he := mixedDiscriminant_mul_left_right (Function.update (copies n k A P) ⟨0,hn⟩ B) Tᵀ T
    rw [det_transpose,← sq,show T.det^2 = 1 from mirror_det hx,one_mul] at he
    rw [← he]
    refine congrArg mixedDiscriminant (funext fun i => ?_)
    by_cases hi : i = ⟨0,hn⟩
    · simp [hi,conjugate_apply,T]
    · simp only [Function.update_of_ne hi,copies]
      split <;> rfl
  · simp [slot,hn]

theorem Hess_mirror {u : E n → ℝ} (hR : 0 < R) (hu : C2 R u) (hr : Robin R u)
    (hx : ‖x‖ = R) : conjugate (mirror x) (Hess u x) = Hess u x := by
  apply form_ext
  intro a b
  rw [form_conjugate,form_Hess (hu _ (mem_disk.mpr hx.le)),form_Hess (hu _ (mem_disk.mpr hx.le))]
  exact (of_c2 hu hr).mirror hR hx a b

end CapillaryLp.DiskSpace

