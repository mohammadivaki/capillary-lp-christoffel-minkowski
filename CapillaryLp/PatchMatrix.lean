import CapillaryLp.PatchForms
import CapillaryLp.PrincipalCurvatures

/-! # The matrix of a pair of differentials -/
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

def pairMatrix (L N : E n →L[ℝ] E (n+1)) :=
  mat ((ContinuousLinearMap.adjoint L).comp N)

theorem pairMatrix_form (L N : E n →L[ℝ] E (n+1)) (a b : E n) :
    form (pairMatrix L N) a b = ⟪L b,N a⟫ := by
  rw [← inner_act,pairMatrix,act,mat_mulVec,WithLp.toLp_ofLp,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_left,real_inner_comm]

theorem pairMatrix_apply (L N : E n →L[ℝ] E (n+1)) (i j : Fin n) :
    pairMatrix L N i j = ⟪L (e i),N (e j)⟫ := by
  rw [← pairMatrix_form]
  simp [form,e]

theorem pairMatrix_pd (hh : ∀ a b, ⟪L a,N b⟫ = ⟪L b,N a⟫)
    (hp : ∀ a ≠ 0, 0 < ⟪L a,N a⟫) : (pairMatrix L N).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    rw [Matrix.conjTranspose_apply,star_trivial,pairMatrix_apply,pairMatrix_apply,hh]
  · intro a ha
    have hh := hp (WithLp.toLp 2 a) (by simpa)
    rw [← pairMatrix_form] at hh
    simpa only [form,star_trivial,WithLp.ofLp_toLp] using hh

theorem pairMatrix_cont {L N : E n → E n →L[ℝ] E (n+1)}
    (hl : Continuous L) (hn : Continuous N) :
    Continuous (fun x => pairMatrix (L x) (N x)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  simp only [pairMatrix_apply]
  exact (hl.clm_apply continuous_const).inner (hn.clm_apply continuous_const)

def firstForm (Y : E n → E (n+1)) (x : E n) :=
  pairMatrix (fderiv ℝ Y x) (fderiv ℝ Y x)

def secondForm (Y Z : E n → E (n+1)) (x : E n) :=
  pairMatrix (fderiv ℝ Y x) (fderiv ℝ Z x)

def patchShape (Y Z : E n → E (n+1)) (x : E n) : Module.End ℝ (E n) :=
  Matrix.toEuclideanLin ((firstForm Y x)⁻¹ * secondForm Y Z x)

namespace NormalPatch

theorem first_pos (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    (firstForm Y x).PosDef := by
  apply pairMatrix_pd (fun a b => real_inner_comm _ _)
  intro a ha
  have hh : fderiv ℝ Y x a ≠ 0 := fun he => ha (h.immersion hx (he.trans (map_zero _).symm))
  rw [real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hh)

theorem second_pos (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    (secondForm Y Z x).PosDef :=
  pairMatrix_pd (h.second_symm hx) (fun _ ha => h.second hx ha)

theorem first_cont (h : NormalPatch R Γ ν Y Z) : Continuous (firstForm Y) :=
  pairMatrix_cont (h.smoothY.continuous_fderiv (by simp)) (h.smoothY.continuous_fderiv (by simp))

theorem second_cont (h : NormalPatch R Γ ν Y Z) : Continuous (secondForm Y Z) :=
  pairMatrix_cont (h.smoothY.continuous_fderiv (by simp)) (h.smoothZ.continuous_fderiv (by simp))

end NormalPatch

end Wide

end CapillaryLp

