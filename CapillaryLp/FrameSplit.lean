import CapillaryLp.FrameDet

/-! # The tangential and normal factors in the Jacobian -/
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

def shear (A : Module.End ℝ (E n)) (a : E n) (c : ℝ) : Module.End ℝ (Space n) :=
  (A.coprod (LinearMap.toSpanSingleton ℝ _ a)).prod (c • LinearMap.snd _ _ _)

theorem shear_apply (A : Module.End ℝ (E n)) (a : E n) (c : ℝ) (p : Space n) :
    shear A a c p = (A p.1 + p.2 • a,c * p.2) := rfl

theorem shear_det (A : Module.End ℝ (E n)) (a : E n) (c : ℝ) :
    (shear A a c).det = c * A.det := by
  refine det_plane _ _ 0 a _ (fun h => rfl) ?_
  intro h
  simp [shear_apply,plane,mul_comm]

def framed (L : E n →ₗ[ℝ] E (n+1)) (d : E (n+1)) : Module.End ℝ (Space n) :=
  (ambient n).toLinearEquiv.symm.toLinearMap ∘ₗ frame L d ∘ₗ (ambient n).toLinearEquiv.toLinearMap

theorem framed_det (hd : ‖d‖ = 1) (hl : ∀ a, ⟪L a,d⟫ = 0) :
    |(framed L d).det| = L.normDet := by
  have he := LinearMap.det_conj (frame L d) (ambient n).toLinearEquiv.symm
  exact (congrArg (|·|) he).trans (frame_det hd hl)

theorem split_det {L : E n →L[ℝ] E (n+1)} (hd : ‖d‖ = 1)
    (hi : Function.Injective L) (hl : ∀ a, ⟪L a,d⟫ = 0)
    (P : Module.End ℝ (Space n)) (A : Module.End ℝ (E n)) (b : E (n+1))
    (he : ∀ p : Space n, ambient n (P p) = L (A p.1) + p.2 • b) :
    |P.det| = L.normDet * |⟪b,d⟫ * A.det| := by
  let c := ⟪b,d⟫
  have ho : ⟪b - c • d,d⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hd,one_pow,mul_one]
    exact sub_self _
  obtain ⟨a,ha⟩ := tangent_range hd hi hl ho
  have hh : P = (framed L.toLinearMap d).comp (shear A a c) := by
    refine LinearMap.ext fun p => ?_
    apply (ambient n).injective
    rw [he,comp_apply]
    change _ = ambient n ((ambient n).symm
      (frame L.toLinearMap d (ambient n (shear A a c p))))
    rw [ContinuousLinearEquiv.apply_symm_apply,frame_apply,shear_apply]
    change _ = L (A p.1 + p.2 • a) + (c * p.2) • d
    rw [map_add,map_smul,ha]
    module
  rw [hh,LinearMap.det_comp,abs_mul,framed_det hd hl,shear_det]


end Wide

end CapillaryLp

