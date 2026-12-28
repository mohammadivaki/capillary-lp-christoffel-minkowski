import CapillaryLp.StereoSupport
import CapillaryLp.SurfaceHull

/-! # The capillary support determines the hypersurface and the enclosed body -/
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

variable {Φ Ψ σ : E (n+1) → ℝ}

variable {a₁ b₁ c₁ : E n} {U : Fin n → E (n+1) → ℝ}


variable {Λ : Set (E (n+1))} {K' : Solid (n+1)} {ν' : E (n+1) → E (n+1)}

theorem patch_eq (h : NormalPatch R Γ ν Y stereo) (h' : NormalPatch R Λ ν' Z stereo)
    (he : EqOn (patchSupport Y) (patchSupport Z) (disk n R)) :
    EqOn Y Z (disk n R) := by
  intro x hx
  have hc : ⟪Y x-Z x,stereo x⟫ = 0 := by
    rw [inner_sub_left,sub_eq_zero]
    exact he hx
  obtain ⟨a,ha⟩ := tangent_range (stereo_unit x) (stereo_rank x) (stereo_orthogonal x) hc
  have hd := DFunLike.congr_fun (disk_deriv_eq h.positive hx
    ((patchSupport_smooth h.smoothY).differentiable (by simp) _)
    ((patchSupport_smooth h'.smoothY).differentiable (by simp) _) he) a
  rw [patchSupport_D (h.diffY _) (fun t => (h.orthogonal hx t).1),
    patchSupport_D (h'.diffY _) (fun t => (h'.orthogonal hx t).1),ha] at hd
  have hz : ⟪Y x-Z x,Y x-Z x⟫ = 0 := by rw [inner_sub_left,hd,sub_self]
  rw [inner_self_eq_zero,sub_eq_zero] at hz
  exact hz

theorem support_determines (h : CapillarySurface θ Γ K ν)
    (h' : CapillarySurface θ Λ K' ν') (hθ : Angle θ) (hn : 0 < n)
    (he : EqOn (capSupport θ Γ ν) (capSupport θ Λ ν') (unitCap n θ)) :
    Γ = Λ ∧ K = K' ∧ EqOn ν ν' Γ := by
  obtain ⟨Y,hY⟩ := parametrization h hθ
  obtain ⟨Z,hZ⟩ := parametrization h' hθ
  have hs : EqOn (patchSupport Y) (patchSupport Z) (disk n (radius θ)) :=
    (patch_pull hY h hθ).trans ((show EqOn (capSupport θ Γ ν ∘ modelPoint θ)
      (capSupport θ Λ ν' ∘ modelPoint θ) (disk n (radius θ)) from
        fun _ hx => he ((model_bijective n hθ).mapsTo hx)).trans (patch_pull hZ h' hθ).symm)
  have heq := patch_eq hY hZ hs
  have hΓ := hY.surface.image_eq.symm.trans ((image_congr heq).trans hZ.surface.image_eq)
  subst Λ
  have hh := h.enclosed_unique h' hn hθ
  exact ⟨rfl,hh.1,hh.2.1⟩

theorem roundTensor_weight (hθ : Angle θ) (hx : x ∈ disk n (radius θ)) :
    roundTensor θ (weight θ) x = firstForm stereo x := by
  have he : EqOn (patchSupport (modelPoint θ)) (weight θ ∘ modelPoint θ) (disk n (radius θ)) := by
    intro z hz
    rw [Function.comp_apply,← weight_inner ((model_bijective n hθ).mapsTo hz),translate_model,
      patchSupport]
  have hd (z : E n) : fderiv ℝ (modelPoint θ) z = fderiv ℝ stereo z :=
    (((stereo_smooth n).differentiable (by simp) _).hasFDerivAt.sub_const _).fderiv
  have hs := model_smooth n θ
  have hc : C2 (radius θ) (patchSupport (modelPoint θ) : E n → ℝ) :=
    fun _ _ => (patchSupport_smooth hs).contDiffAt.of_le (by simp)
  have ht (z) (_ : z ∈ disk n (radius θ)) (a : E n) :
      ⟪fderiv ℝ (modelPoint θ) z a,stereo z⟫ = 0 := by rw [hd,stereo_orthogonal]
  ext i j
  rw [roundTensor,Matrix.of_apply,roundTauWithin_eq (radius_pos hθ) hx hc he,
    patch_tau (radius_pos hθ) hx hs ht,hd,firstForm,pairMatrix_apply]

theorem weight_identity (hθ : Angle θ) (hx : x ∈ disk n (radius θ)) :
    (firstForm stereo x)⁻¹ * roundTensor θ (weight θ) x = 1 := by
  rw [roundTensor_weight hθ hx,Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (round_metric_pos x).det_pos.ne')]


end Wide

end CapillaryLp

