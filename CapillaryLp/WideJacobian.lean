import CapillaryLp.FrameSplit
import CapillaryLp.PatchPolynomial
import CapillaryLp.OffsetImmersion

/-! # The capillary local Steiner Jacobian at an arbitrary contact angle -/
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

variable {j : ℕ} {u₀ : Space n}

def factor (θ : ℝ) (d : E (n+1)) := 1 - Real.cos θ * ⟪d,vertical n⟫

theorem normal_factor (hd : ‖d‖ = 1) (θ : ℝ) :
    ⟪d - Real.cos θ • vertical n,d⟫ = factor θ d := by
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hd,one_pow,
    real_inner_comm d,factor]

theorem factor_pos (hθ : Angle θ) (hd : ‖d‖ = 1) : 0 < factor θ d := by
  have hh := abs_real_inner_le_norm d (vertical n)
  rw [hd,vertical_unit,one_mul] at hh
  rw [factor,sub_pos]
  refine (le_abs_self _).trans_lt ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hh).trans_lt hθ.cos_abs

def sweepMap (θ : ℝ) (Y Z : E n → E (n+1)) (p : Space n) :=
  (ambient n).symm (Y p.1 + p.2 • (Z p.1 - Real.cos θ • vertical n))

theorem sweep_apply (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) (θ t : ℝ) :
    ambient n (sweepMap θ Y Z (x,t)) = capillaryOffset θ ν t (Y x) := by
  rw [sweepMap,ContinuousLinearEquiv.apply_symm_apply,capillaryOffset,translatedNormal,h.normal _ hx]

theorem sweep_smooth (h : NormalPatch R Γ ν Y Z) (θ : ℝ) :
    ContDiff ℝ ∞ (sweepMap θ Y Z) :=
  (ambient n).symm.contDiff.comp ((h.smoothY.comp contDiff_fst).add
    (contDiff_snd.smul ((h.smoothZ.comp contDiff_fst).sub contDiff_const)))

theorem sweep_deriv (h : NormalPatch R Γ ν Y Z) (hx : u₀.1 ∈ disk n R)
    (θ : ℝ) (p : Space n) :
    ambient n (fderiv ℝ (sweepMap θ Y Z) u₀ p) =
      fderiv ℝ Y u₀.1 ((1 + u₀.2 • patchShape Y Z u₀.1 : Module.End ℝ (E n)) p.1) +
        p.2 • (Z u₀.1 - Real.cos θ • vertical n) := by
  have h₁ := (h.diffY u₀.1).hasFDerivAt.comp u₀ hasFDerivAt_fst
  have h₂ := ((h.diffZ u₀.1).hasFDerivAt.comp u₀ hasFDerivAt_fst).sub_const
    (Real.cos θ • vertical n)
  have he := (ambient n).symm.hasFDerivAt.comp u₀ (h₁.add (hasFDerivAt_snd.smul h₂))
  rw [show fderiv ℝ (sweepMap θ Y Z) u₀ = _ from he.fderiv]
  simp [h.shape_eq hx,add_assoc]

theorem sweep_jacobian (h : NormalPatch R Γ ν Y Z) (hθ : Angle θ)
    (hx : u₀.1 ∈ disk n R) (ht : 0 ≤ u₀.2) :
    |(fderiv ℝ (sweepMap θ Y Z) u₀).det| =
      (fderiv ℝ Y u₀.1).normDet * (factor θ (Z u₀.1) *
        ∑ j ∈ Finset.range (n+1), (principalCurvatures Γ ν (Y u₀.1)).esymm j * u₀.2 ^ j) := by
  have he := split_det (h.unit _ hx) (h.immersion hx) (fun a => (h.orthogonal hx a).1)
    (fderiv ℝ (sweepMap θ Y Z) u₀).toLinearMap (1 + u₀.2 • patchShape Y Z u₀.1)
    (Z u₀.1 - Real.cos θ • vertical n) (sweep_deriv h hx θ)
  rw [normal_factor (h.unit _ hx),abs_of_pos (mul_pos (factor_pos hθ (h.unit _ hx))
    (h.det_shape_pos hx ht)),h.det_expansion hx] at he
  exact he


end Wide

end CapillaryLp

