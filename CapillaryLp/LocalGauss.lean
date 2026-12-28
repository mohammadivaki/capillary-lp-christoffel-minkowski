import CapillaryLp.LocalSurface
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # Local smooth inversion of the normal field -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

theorem adjoint_inj {A : E n →L[ℝ] E (n+1)} (hi : Function.Injective A) :
    Function.Injective ((ContinuousLinearMap.adjoint A).comp A) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  have he := ContinuousLinearMap.adjoint_inner_left A a (A a)
  rw [ContinuousLinearMap.comp_apply] at ha
  rw [ha,inner_zero_left,real_inner_self_eq_norm_sq] at he
  exact hi ((norm_eq_zero.mp (sq_eq_zero_iff.mp he.symm)).trans (map_zero A).symm)

theorem SurfaceChart.local_normal_inverse (C : SurfaceChart Γ ν q) :
    ∃ F : E (n+1) → E (n+1), ContDiffAt ℝ ∞ F (ν q) ∧
      ∀ᶠ p in 𝓝[Γ] q, F (ν p) = p := by
  let L := ContinuousLinearMap.adjoint (fderiv ℝ C.N C.center)
  let A := L ∘ C.N
  have hc : ContDiffAt ℝ ∞ A C.center := L.contDiff.contDiffAt.comp _ C.smoothN
  have hi : Function.Injective (fderiv ℝ A C.center) := by
    have hh := L.hasFDerivAt.comp C.center (C.smoothN.differentiableAt (by simp)).hasFDerivAt
    rw [show fderiv ℝ A C.center = _ from hh.fderiv]
    exact adjoint_inj C.inj_N
  obtain ⟨G,hG,hl,_⟩ := smooth_inverse_local hc hi
  have he : A C.center = L (ν q) := congrArg L C.normal
  have hh : G (L (ν q)) = C.center := he ▸ hl.self_of_nhds
  refine ⟨C.X ∘ (G ∘ L),?_,?_⟩
  · have hs : ContDiffAt ℝ ∞ C.X ((G ∘ L) (ν q)) := by
      rw [Function.comp_apply,hh]; exact C.smoothX
    rw [he] at hG
    exact hs.comp _ (hG.comp _ L.contDiff.contDiffAt)
  · have ht := C.smoothY.continuousAt.continuousWithinAt (s:=Γ) |>.tendsto
    rw [C.coord] at ht
    filter_upwards [ht.eventually hl,C.right] with p hg hp
    change C.X (G (L (ν p))) = p
    rw [← hp.2]
    exact (congrArg C.X hg).trans hp.1

theorem CapillarySurface.local_normal_inverse (h : CapillarySurface θ Γ K ν) (hq : q ∈ Γ) :
    ∃ F : E (n+1) → E (n+1), ContDiffAt ℝ ∞ F (ν q) ∧
      ∀ᶠ p in 𝓝[Γ] q, F (ν p) = p := by
  obtain ⟨C⟩ := h.charts _ hq
  exact C.local_normal_inverse

end CapillaryLp

