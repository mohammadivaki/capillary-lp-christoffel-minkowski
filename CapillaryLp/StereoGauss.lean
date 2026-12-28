import CapillaryLp.Stereo
import CapillaryLp.SmoothGauss

/-! # The stereographic Gauss parametrization -/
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

theorem project_smooth (x : E n) : ContDiffAt ℝ ∞ project (stereo x) := by
  have hp : 1 + ⟪stereo x,vertical n⟫ ≠ 0 := by
    rw [stereo_height,add_sub_cancel]
    exact (scale_pos x).ne'
  exact ((contDiffAt_const.add (contDiffAt_id.inner ℝ contDiffAt_const)).inv hp).smul
    (ambient n).symm.contDiff.contDiffAt.fst

theorem stereo_rank (x : E n) : Function.Injective (fderiv ℝ stereo x) := by
  have he := ((project_smooth x).differentiableAt (by simp)).hasFDerivAt.comp x
    ((stereo_smooth n).differentiable (by simp) x).hasFDerivAt
  have hh : project ∘ (stereo (n:=n)) = id := funext project_stereo
  rw [hh] at he
  have hi := he.unique (hasFDerivAt_id x)
  intro a b hab
  have ha := DFunLike.congr_fun hi a
  have hb := DFunLike.congr_fun hi b
  rw [ContinuousLinearMap.comp_apply,hab] at ha
  exact ha.symm.trans hb

structure NormalPatch (R : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1))
    (Y Z : E n → E (n+1)) : Prop where
  positive : 0 < R
  surface : BijOn Y (disk n R) Γ
  normal : ∀ x ∈ disk n R, ν (Y x) = Z x
  unit : ∀ x ∈ disk n R, ‖Z x‖ = 1
  charts : ∀ x ∈ disk n R, Nonempty (SurfaceChart Γ ν (Y x))
  smoothY : ContDiff ℝ ∞ Y
  smoothZ : ContDiff ℝ ∞ Z
  rank : ∀ x ∈ disk n R, Function.Injective (fderiv ℝ Z x)

theorem parametrization (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) :
    ∃ Y, NormalPatch (radius θ) Γ ν Y stereo := by
  have hi := normal_bijective h hθ
  have hz := stereo_bijective n hθ
  have hm : MapsTo stereo (disk n (radius θ)) (ν '' Γ) := by
    rw [hi.image_eq]
    exact hz.mapsTo
  obtain ⟨Y,hY,hy,he⟩ := h.pullback_exists hi.injOn (radius_pos hθ)
    (fun _ _ => (stereo_smooth n).contDiffAt) hm
  refine ⟨Y,radius_pos hθ,⟨hy,?_,?_⟩,he,fun _ _ => stereo_unit _,fun _ hx =>
    h.charts _ (hy hx),hY,stereo_smooth n,fun x _ => stereo_rank x⟩
  · intro x hx y hy he'
    apply stereo_inj n
    rw [← he _ hx,← he _ hy,he']
  · intro q hq
    obtain ⟨x,hx,hx'⟩ := hz.surjOn (hi.mapsTo hq)
    exact ⟨x,hx,hi.injOn (hy hx) hq ((he _ hx).trans hx')⟩

namespace NormalPatch

theorem diffY (h : NormalPatch R Γ ν Y Z) (x : E n) : DifferentiableAt ℝ Y x :=
  h.smoothY.differentiable (by simp) _

theorem diffZ (h : NormalPatch R Γ ν Y Z) (x : E n) : DifferentiableAt ℝ Z x :=
  h.smoothZ.differentiable (by simp) _

theorem transition (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R)
    (C : SurfaceChart Γ ν (Y x)) :
    ∃ B : E n ≃ₗ[ℝ] E n, ∀ a, fderiv ℝ C.X C.center (B a) = fderiv ℝ Y x a ∧
      fderiv ℝ C.N C.center (B a) = fderiv ℝ Z x a :=
  C.transition_to h.positive hx (h.diffY _) h.surface.mapsTo h.normal (h.diffZ _)
    (fun _ ha h₀ => ha (h.rank _ hx (h₀.trans (map_zero _).symm)))

end NormalPatch

end Wide

end CapillaryLp

