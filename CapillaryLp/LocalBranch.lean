import CapillaryLp.LocalInverse
import CapillaryLp.AffineImplicit

/-! # Local smooth dependence on the exponent, the reference support and the density -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

theorem local_branch {F : X × Y → Z} {p : X × Y} (hc : ContDiffAt ℝ ∞ F p)
    (hi : Function.Bijective (fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ X Y)) :
    ∃ G : X × Z → Y, ContDiffAt ℝ ∞ G (p.1,F p) ∧ G (p.1,F p) = p.2 ∧
      (∀ᶠ q in 𝓝 (p.1,F p), F (q.1,G q) = q.2) ∧
      ∀ᶠ z in 𝓝 p, G (z.1,F z) = z.2 := by
  let T : ((X × Z) × Y) →L[ℝ] (X × Y) :=
    ((ContinuousLinearMap.fst ℝ X Z) ∘L ContinuousLinearMap.fst ℝ _ _).prod
      (ContinuousLinearMap.snd ℝ _ _)
  let S : ((X × Z) × Y) →L[ℝ] Z :=
    ContinuousLinearMap.snd ℝ X Z ∘L ContinuousLinearMap.fst ℝ _ _
  let f := F ∘ T - S
  let b := ((p.1,F p),p.2)
  have he : T b = p := rfl
  have hc' : ContDiffAt ℝ ∞ F (T b) := hc
  have hf : ContDiffAt ℝ ∞ f b := (hc'.comp b T.contDiff.contDiffAt).sub S.contDiff.contDiffAt
  have ht : fderiv ℝ f b ∘L ContinuousLinearMap.inr ℝ (X × Z) Y =
      fderiv ℝ F p ∘L ContinuousLinearMap.inr ℝ X Y := by
    have hh := ((hc'.differentiableAt (by simp)).hasFDerivAt.comp b T.hasFDerivAt).sub
      S.hasFDerivAt
    rw [show fderiv ℝ f b = _ from hh.fderiv]
    ext y
    change fderiv ℝ F p (0,y) - 0 = fderiv ℝ F p (0,y)
    rw [sub_zero]
  have hi' : (fderiv ℝ f b ∘L ContinuousLinearMap.inr ℝ (X × Z) Y).IsInvertible := by
    rw [ht]
    exact ⟨ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hi.1)
      (LinearMap.range_eq_top.mpr hi.2),rfl⟩
  have hn : (∞:WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hf.implicitFunction hn hi',hf.contDiffAt_implicitFunction hn hi',
    hf.implicitFunction_apply_self hn hi',?_,?_⟩
  · filter_upwards [hf.eventually_apply_implicitFunction hn hi'] with q hq
    change F (_,_) - q.2 = F p - F p at hq
    exact sub_eq_zero.mp (hq.trans (sub_self _))
  · have hh : Tendsto (fun z : X × Y => ((z.1,F z),z.2)) (𝓝 p) (𝓝 b) :=
      (continuousAt_fst.prodMk_nhds hc.continuousAt).prodMk_nhds continuousAt_snd
    filter_upwards [hh.eventually (hf.eventually_apply_eq_iff_implicitFunction hn hi')] with z hz
    refine hz.mp ?_
    change F z - F z = F p - F p
    simp

theorem RegularInput.branch {k : ℕ} {z : Argument n R α} (h : RegularInput k z)
    (hR : 0 < R) (hα : 0 < α) (ha : α < 1) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ G : Parameters n R α × Target n R α → Solution n R α,
      ContDiffAt ℝ ∞ G (z.1,curvature k z) ∧ G (z.1,curvature k z) = z.2 ∧
      (∀ᶠ q in 𝓝 (z.1,curvature k z), Strict (G q) ∧ curvature k (q.1,G q) = q.2) ∧
      ∀ᶠ y in 𝓝 z, G (y.1,curvature k y) = y.2 := by
  obtain ⟨G,hG,he,hr,hl⟩ := local_branch (curvature_cd (z:=z) k h.left.pos)
    (derivative_bijective hR hα ha hk hkn h)
  have ht := hG.continuousAt.tendsto
  rw [he] at ht
  exact ⟨G,hG,he,(ht.eventually (strict_near hR hα h.left)).and hr,hl⟩

end CapillaryLp.DiskSpace

