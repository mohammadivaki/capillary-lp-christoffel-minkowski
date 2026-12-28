import CapillaryLp.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! # The implicit function theorem with the unknown in a closed linear subspace

The parameter dependence of the complete field can first be checked in the
ambient space. The inverse of the partial derivative recovers the unknown
continuously there.
-/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

theorem affine_implicit {b w : E n → Y} {G : Y → Z} {L : X →L[ℝ] Y}
    (hb : ContDiffAt ℝ ∞ b 0) (hw : ContinuousAt w 0) (hg : ContDiffAt ℝ ∞ G (w 0))
    (hi : (fderiv ℝ G (w 0) ∘L L).IsInvertible)
    (hr : ∀ᶠ y in 𝓝 0, ∃ z, b y + L z = w y)
    (hz : ∀ᶠ y in 𝓝 0, G (w y) = 0) : ContDiffAt ℝ ∞ w 0 := by
  obtain ⟨A,hA⟩ := hi
  let v (y : E n) := A.symm (fderiv ℝ G (w 0) (w y - b y))
  have hv : ContinuousAt v 0 :=
    A.symm.continuous.continuousAt.comp ((fderiv ℝ G (w 0)).continuous.continuousAt.comp
      (hw.sub hb.continuousAt))
  have he : ∀ᶠ y in 𝓝 0, b y + L (v y) = w y := by
    filter_upwards [hr] with y hy
    obtain ⟨z,hz⟩ := hy
    have hh : v y = z := by
      have hh : fderiv ℝ G (w 0) (L z) = A z := DFunLike.congr_fun hA.symm z
      unfold v
      rw [← hz,add_sub_cancel_left,hh,A.symm_apply_apply]
    rwa [hh]
  let K : Y × X →L[ℝ] Y := ContinuousLinearMap.fst ℝ _ _ + L ∘L ContinuousLinearMap.snd ℝ _ _
  let F := G ∘ K
  let p := (b 0,v 0)
  have he₀ : K p = w 0 := he.self_of_nhds
  have hc : ContDiffAt ℝ ∞ G (K p) := he₀.symm ▸ hg
  have hf : ContDiffAt ℝ ∞ F p := hc.comp p K.contDiff.contDiffAt
  have hD : fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ Y X = (A : X →L[ℝ] Z) := by
    rw [hA,show fderiv ℝ F p = _ from fderiv_comp p (hc.differentiableAt (by simp))
      K.differentiableAt,he₀,K.hasFDerivAt.fderiv]
    ext z
    simp [K]
  have hi' : (fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ Y X).IsInvertible := ⟨A,hD.symm⟩
  have hn : (∞:WithTop ℕ∞) ≠ 0 := by simp
  let ψ := hf.implicitFunction hn hi'
  have hψ : ContDiffAt ℝ ∞ ψ (b 0) := hf.contDiffAt_implicitFunction hn hi'
  have ht : Tendsto (fun y => (b y,v y)) (𝓝 0) (𝓝 p) :=
    hb.continuousAt.tendsto.prodMk_nhds hv.tendsto
  refine (hb.add (L.contDiff.contDiffAt.comp _ (hψ.comp 0 hb))).congr_of_eventuallyEq ?_
  filter_upwards [he,hz,ht.eventually (hf.eventually_apply_eq_iff_implicitFunction hn hi')]
    with y hy hz' h
  have h₀ : F (b y,v y) = F p := by
    change G (b y + L (v y)) = G (K p)
    rw [hy,he₀,hz',hz.self_of_nhds]
  have he' : ψ (b y) = v y := h.mp h₀
  simpa only [Function.comp_apply,he'] using hy.symm

end CapillaryLp

