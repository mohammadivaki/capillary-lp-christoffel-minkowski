import CapillaryLp.StereoConnection

/-! # The support and its first two derivatives in stereographic coordinates -/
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


def patchSupport (Y : E n → E (n+1)) (x : E n) := ⟪Y x,stereo x⟫

theorem patchSupport_smooth (hY : ContDiff ℝ ∞ Y) : ContDiff ℝ ∞ (patchSupport Y) :=
  hY.inner ℝ (stereo_smooth n)

theorem patchSupport_D (hY : DifferentiableAt ℝ Y x)
    (ht : ∀ a, ⟪fderiv ℝ Y x a,stereo x⟫ = 0) (a : E n) :
    fderiv ℝ (patchSupport Y) x a = ⟪Y x,fderiv ℝ stereo x a⟫ := by
  unfold patchSupport
  rw [fderiv_inner_apply ℝ hY (cd2_diff (stereo_cd2 x)),ht,add_zero]

theorem patchSupport_D2 (hR : 0 < R) (hx : x ∈ disk n R) (hY : ContDiff ℝ ∞ Y)
    (ht : ∀ x ∈ disk n R, ∀ a, ⟪fderiv ℝ Y x a,stereo x⟫ = 0) (a b : E n) :
    D2 (patchSupport Y) x a b =
      ⟪Y x,D2V stereo x a b⟫ + ⟪fderiv ℝ Y x a,fderiv ℝ stereo x b⟫ := by
  have he : EqOn (fun z => fderiv ℝ (patchSupport Y) z b)
      (fun z => ⟪Y z,fderiv ℝ stereo z b⟫) (disk n R) :=
    fun z hz => patchSupport_D (hY.differentiable (by simp) z) (ht z hz) b
  have hd := cd2_diffD (show ContDiffAt ℝ 2 (patchSupport Y) x from
    (patchSupport_smooth hY).contDiffAt.of_le (by simp))
  have hs := cd2_diffD (stereo_cd2 x)
  have hc := differentiableAt_const (𝕜:=ℝ) (x:=x) b
  have hy := hY.differentiable (by simp) x
  have hh := DFunLike.congr_fun (disk_deriv_eq hR hx (hd.clm_apply hc)
    (hy.inner ℝ (hs.clm_apply hc)) he) a
  rw [fderiv_inner_apply ℝ hy (hs.clm_apply hc),fderiv_clm_apply hd hc,fderiv_clm_apply hs hc] at hh
  simpa [D2,D2V] using hh

theorem patch_tau (hR : 0 < R) (hx : x ∈ disk n R) (hY : ContDiff ℝ ∞ Y)
    (ht : ∀ x ∈ disk n R, ∀ a, ⟪fderiv ℝ Y x a,stereo x⟫ = 0) (a b : E n) :
    roundTau (patchSupport Y) x a b = ⟪fderiv ℝ Y x a,fderiv ℝ stereo x b⟫ := by
  rw [roundTau,patchSupport_D2 hR hx hY ht,patchSupport_D (hY.differentiable (by simp) x) (ht x hx),
    round_gauss,inner_sub_right,real_inner_smul_right,patchSupport]
  ring

theorem patch_inverse (h : NormalPatch (radius θ) Γ ν Y stereo)
    (hΓ : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hx : x ∈ disk n (radius θ)) :
    inverseNormal θ Γ ν (modelPoint θ x) = Y x := by
  have he := inverse_left hΓ hθ (h.surface.mapsTo hx)
  rwa [translatedNormal,h.normal _ hx] at he

theorem patch_pull (h : NormalPatch (radius θ) Γ ν Y stereo)
    (hΓ : CapillarySurface θ Γ K ν) (hθ : Angle θ) :
    EqOn (patchSupport Y) (capSupport θ Γ ν ∘ modelPoint θ) (disk n (radius θ)) := by
  intro x hx
  rw [Function.comp_apply,capSupport,patch_inverse h hΓ hθ hx,translate_model,patchSupport]

def roundTensor (θ : ℝ) (σ : E (n+1) → ℝ) (x : E n) : Mat n :=
  Matrix.of fun i j =>
    roundTauWithin (radius θ) (σ ∘ modelPoint θ) x (e i) (e j)

/-- In Gauss coordinates the tensor of radii is the second fundamental form. -/
theorem roundTensor_eq (h : NormalPatch (radius θ) Γ ν Y stereo)
    (hΓ : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hx : x ∈ disk n (radius θ)) :
    roundTensor θ (capSupport θ Γ ν) x = secondForm Y stereo x := by
  have hc : C2 (radius θ) (patchSupport Y) := fun _ _ =>
    (patchSupport_smooth h.smoothY).contDiffAt.of_le (by simp)
  ext i j
  rw [roundTensor,Matrix.of_apply,roundTauWithin_eq h.positive hx hc (patch_pull h hΓ hθ),
    patch_tau h.positive hx h.smoothY (fun _ hz a => (h.orthogonal hz a).1),
    secondForm,pairMatrix_apply]

theorem roundTensor_pos (hΓ : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (hx : x ∈ disk n (radius θ)) : (roundTensor θ (capSupport θ Γ ν) x).PosDef := by
  obtain ⟨Y,h⟩ := parametrization hΓ hθ
  rw [roundTensor_eq h hΓ hθ hx]
  exact h.second_pos hx


end Wide

end CapillaryLp

