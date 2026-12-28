import CapillaryLp.PatchMatrix

/-! # The shape operator in arbitrary regular coordinates -/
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

theorem shape_eq (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) (a : E n) :
    fderiv ℝ Y x (patchShape Y Z x a) = fderiv ℝ Z x a := by
  obtain ⟨b,hb⟩ := tangent_range (h.unit _ hx) (h.immersion hx)
    (fun z => (h.orthogonal hx z).1) (h.orthogonal hx a).2
  have he : act (firstForm Y x) b = act (secondForm Y Z x) a := by
    refine ext_inner_right ℝ (fun c => ?_)
    rw [inner_act,inner_act,firstForm,secondForm,pairMatrix_form,pairMatrix_form,hb]
  change fderiv ℝ Y x (act ((firstForm Y x)⁻¹ * secondForm Y Z x) a) = _
  rw [act_mul,← he,← act_mul,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (h.first_pos hx).det_pos.ne'),act_one,hb]

theorem shape_chart (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R)
    (C : SurfaceChart Γ ν (Y x)) :
    ∃ B : E n ≃ₗ[ℝ] E n, C.IsShape (B.conj (patchShape Y Z x)) := by
  obtain ⟨B,hB⟩ := h.transition hx C
  refine ⟨B,fun b => ?_⟩
  obtain ⟨a,rfl⟩ := B.surjective b
  change fderiv ℝ C.X C.center (B (patchShape Y Z x (B.symm (B a)))) = _
  rw [B.symm_apply_apply,(hB _).1,(hB _).2,h.shape_eq hx]

theorem shape_charpoly (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    (patchShape Y Z x).charpoly = (raised (firstForm Y x) (secondForm Y Z x)).charpoly := by
  rw [raised_charpoly (h.first_pos hx),patchShape,Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.charpoly_toLin]

theorem principal_roots (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    principalCurvatures Γ ν (Y x) = (patchShape Y Z x).charpoly.roots := by
  have hh : ∃ κ, ∃ C : SurfaceChart Γ ν (Y x), ∃ L, C.IsShape L ∧ L.charpoly.roots = κ := by
    obtain ⟨C⟩ := h.charts _ hx
    obtain ⟨B,hB⟩ := h.shape_chart hx C
    exact ⟨_,C,_,hB,rfl⟩
  obtain ⟨C,L,hL,hκ⟩ := Classical.epsilon_spec hh
  obtain ⟨B,hB⟩ := h.shape_chart hx C
  rw [principalCurvatures,← hκ,hL.unique hB,LinearEquiv.charpoly_conj]

theorem principal_values (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    principalCurvatures Γ ν (Y x) =
      Finset.univ.val.map (raised_symm (firstForm Y x) (h.second_pos hx).isHermitian).eigenvalues := by
  rw [h.principal_roots hx,h.shape_charpoly hx,
    (raised_symm (firstForm Y x) (h.second_pos hx).isHermitian).roots_charpoly_eq_eigenvalues]
  rfl

theorem principal_positive (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    (principalCurvatures Γ ν (Y x)).card = n ∧ ∀ t ∈ principalCurvatures Γ ν (Y x), 0 < t := by
  rw [h.principal_values hx]
  refine ⟨by simp,fun t ht => ?_⟩
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ht
  exact (raised_pos (h.second_pos hx) (h.first_pos hx)).eigenvalues_pos i

theorem principal_esymm (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) (hj : j ≤ n) :
    (principalCurvatures Γ ν (Y x)).esymm j =
      (n.choose j : ℝ) * md j (secondForm Y Z x) (firstForm Y x) / (firstForm Y x).det := by
  rw [h.principal_values hx]
  exact raised_esymm (h.first_pos hx) (h.second_pos hx).isHermitian hj

theorem esymm_cont (h : NormalPatch R Γ ν Y Z) (hj : j ≤ n) :
    ContinuousOn (fun x => (principalCurvatures Γ ν (Y x)).esymm j) (disk n R) := by
  refine ContinuousOn.congr ?_ fun x hx => h.principal_esymm hx hj
  exact (continuousOn_const.mul (md_cont h.second_cont.continuousOn h.first_cont.continuousOn j)).div
    h.first_cont.matrix_det.continuousOn (fun _ hx => (h.first_pos hx).det_pos.ne')


end NormalPatch

end Wide

end CapillaryLp

