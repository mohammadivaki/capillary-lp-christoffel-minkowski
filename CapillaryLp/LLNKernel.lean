import CapillaryLp.LLNKernelNormalize
import CapillaryLp.LLNOblique

/-!
# Injectivity for large shifts

We write the shift as `s²` and take `β = min α (1/32)` and `p = s^β`.
Suppose there are nonzero solutions `u` of the homogeneous problem along a
sequence with `s → ∞`. Normalize each solution to have unit norm in `C^{3,β}`.

Put `Y = A : D²u` and `g = d x · Du + u`. By the Neumann estimate for `Y`
and the estimate for `g` on the sphere, `s Y` and `s² g` are uniformly
bounded in the supremum norm. The maximum principle then bounds `s u`.
By interpolation, `p⁵ u` is bounded in `C^{2,β}`. Applying the Neumann
estimate again and using the second-order estimates, we obtain bounds for
`p Y` in `C^{1,β}` and the trace of `p g` in `C^{2,β}`. The oblique
estimate now bounds `p u` in `C^{3,β}`, contradicting the normalization.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open HolderModel

variable {ι : Type} {n m : ℕ} {R : ℝ} {α : ℝ≥0}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem eventual_injective (M : HolderModel n R α 4 ℝ)
    (G : HolderModel n R α 0 ℝ) (L : HolderModel n R α 1 ℝ)
    {A : ι → E n → DualMat n} {d l Λ : ℝ} (hn : 2 ≤ n) (hr : RangeCondition R α)
    (hd : 0 < d) (hl : 0 < l) (hL : l ≤ Λ)
    (hA : UniformRegular R α 2 A) (he : ∀ i x, x ∈ disk n R → A i (-x) = A i x)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l Λ (A i x)) :
    ∃ t₀ > (0:ℝ), ∀ t ≥ t₀, ∀ i : ι, ∀ D : M.Even →L[ℝ] Output G L,
      IsP (A i) (fun x => d • x) t D → Function.Injective D := by
  refine Kernel.eventual_injective_of_estimate M G L hn hr hd hl hA he hell ?_
  intro β hle hb B U F h₀
  exact Oblique.estimate_three hn ⟨hr.pos,hb,hle.trans_lt hr.high⟩ hd hl hL h₀

end CapillaryLp.DiskSpace.LLN
