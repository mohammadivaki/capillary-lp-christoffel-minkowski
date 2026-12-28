import CapillaryLp.WeakIso
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Local inversion for the prescribed curvature map -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {k : ℕ} {a : ℝ} {w₀ u v : Solution n R α} {z : Argument n R α}

theorem inverse_exists (h : Pos z.2) (hb : Function.Bijective (derivative k z)) :
    ∃ G : Target n R α → Solution n R α,
      ContDiffAt ℝ ∞ G (curvature k z) ∧
      (∀ᶠ v in 𝓝 z.2, G (curvature k (z.1,v)) = v) ∧
      ∀ᶠ f in 𝓝 (curvature k z), curvature k (z.1,G f) = f := by
  let F (v : Solution n R α) := curvature k (z.1,v)
  let L := ContinuousLinearEquiv.ofBijective (derivative k z)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hc : ContDiffAt ℝ ∞ F z.2 :=
    (curvature_cd (z:=z) k h).comp (f:=fun v => (z.1,v)) z.2 (contDiffAt_const.prodMk contDiffAt_id)
  have hd : HasFDerivAt F (L : Solution n R α →L[ℝ] Target n R α) z.2 := by
    exact ((curvature_cd (z:=z) k h).differentiableAt (by simp)).hasFDerivAt.comp
      (f:=fun v => (z.1,v)) z.2 ((hasFDerivAt_const (𝕜:=ℝ) z.1 z.2).prodMk (hasFDerivAt_id _))
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hi := hc.hasStrictFDerivAt hd hn
  exact ⟨hc.localInverse hd hn,hc.to_localInverse hd hn,hi.eventually_left_inverse,
    hi.eventually_right_inverse⟩

theorem RegularInput.open_map (h : RegularInput k z) (hR : 0 < R)
    (hα : 0 < α) (ha : α < 1) (hk : 1 ≤ k) (hkn : k < n) :
    ∀ᶠ f in 𝓝 (curvature k z), ∃ v, Strict v ∧ curvature k (z.1,v) = f := by
  obtain ⟨G,hG,h₁,h₂⟩ := inverse_exists h.left.pos (derivative_bijective hR hα ha hk hkn h)
  have he : G (curvature k z) = z.2 := h₁.self_of_nhds
  have ht := hG.continuousAt.tendsto
  rw [he] at ht
  filter_upwards [ht.eventually (strict_near hR hα h.left),h₂] with f hf h₃
  exact ⟨G f,hf,h₃⟩

end CapillaryLp.DiskSpace

