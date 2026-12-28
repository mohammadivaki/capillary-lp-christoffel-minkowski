import CapillaryLp.LLNObliqueCompact
import CapillaryLp.LLNKernelGain

/-! # The uniform oblique derivative estimates of orders three and four

The leading coefficients need not be invariant under reflection in the
tangent plane of the sphere. The Dirichlet estimate for the radial derivative
controls the extra mixed term in the reflected equation.
-/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.Oblique

variable {ι : Type} {n : ℕ} {R d l L : ℝ} {α : ℝ≥0}
    {A : ι → E n → DualMat n} {U G : ι → E n → ℝ}

theorem third_lower (hn : 2 ≤ n) (hr : RangeCondition R α) (hd : 0 < d)
    (hl : 0 < l) (hL : l ≤ L)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x))
    (hA : UniformRegular R α 2 A) (ha : ∀ i, ContDiff ℝ 2 (A i))
    (hu : ∀ i, C3 R (U i)) (hur : ∀ i, Regular R α 3 (U i))
    (hf : UniformRegular R α 1 (principalTrace A U)) (hg : UniformRegular R α 2 G)
    (hb : ∀ i x, ‖x‖ = R → fderiv ℝ (U i) x (d • x) + U i x = G i x)
    (hU : UniformRegular R α 2 U) : UniformRegular R α 3 U := by
  refine weight_estimate (m:=1) hr hd hA.down ?_ hur hU hf hg hb ?_
  · simpa [C3] using hu
  intro W hw he h₀ hw' hf'
  exact third (by omega) hr hl hL hell ha hA.down (by simpa [C3] using hw) he h₀ hw' hf'

theorem estimate_three (hn : 2 ≤ n) (hr : RangeCondition R α) (hd : 0 < d)
    (hl : 0 < l) (hL : l ≤ L)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x))
    (hA : UniformRegular R α 2 A) (ha : ∀ i, ContDiff ℝ 2 (A i))
    (hu : ∀ i, C4 R (U i)) (hur : ∀ i, Regular R α 4 (U i))
    (hf : UniformRegular R α 1 (principalTrace A U)) (hg : UniformRegular R α 2 G)
    (hb : ∀ i x, ‖x‖ = R → fderiv ℝ (U i) x (d • x) + U i x = G i x) :
    UniformRegular R α 3 U := by
  have hc := fun i => (hu i).c3
  have h₀ := sup_bound hn hr hd hl hell (fun i => (hc i).c2) hf.uniform hg.uniform hb
  refine third_lower hn hr hd hl hL hell hA ha hc (fun i => (hur i).down) hf hg hb
    (lower_estimate hr (fun i => (hur i).down.down) h₀ ?_)
  intro a hac hU
  have hv (i : ι) : C3 R (a i • U i) := fun x hx => contDiffAt_const.smul (hc i x hx)
  have he (i : ι) : Regular R α 3 (a i • U i) :=
    (hur i).down.linear (a i • ContinuousLinearMap.id ℝ ℝ)
  have hF : UniformRegular R α 1 (principalTrace A (fun i => a i • U i)) := by
    refine (Kernel.reg_scale hf hac).congr ?_
    intro i x hx
    dsimp only [principalTrace,Pi.smul_apply]
    rw [Hess_smul ((hc i).c2 x hx),map_smul]
  refine third_lower hn hr hd hl hL hell hA ha hv he hF (Kernel.reg_scale hg hac) ?_ hU
  intro i x hx
  rw [fderiv_const_smul ((hc i).c2.diff (mem_disk.mpr hx.le)),Pi.smul_apply,Pi.smul_apply,← hb i x hx]
  exact (smul_add (a i) (fderiv ℝ (U i) x (d • x)) (U i x)).symm

theorem estimate_four (hn : 2 ≤ n) (hr : RangeCondition R α) (hd : 0 < d)
    (hl : 0 < l) (hL : l ≤ L)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x))
    (hA : UniformRegular R α 2 A) (ha : ∀ i, ContDiff ℝ 2 (A i))
    (hu : ∀ i, C4 R (U i)) (hur : ∀ i, Regular R α 4 (U i))
    (hf : UniformRegular R α 2 (principalTrace A U)) (hg : UniformRegular R α 3 G)
    (hb : ∀ i x, ‖x‖ = R → fderiv ℝ (U i) x (d • x) + U i x = G i x) :
    UniformRegular R α 4 U := by
  have hU := estimate_three hn hr hd hl hL hell hA ha hu hur hf.down hg.down hb
  refine weight_estimate (m:=2) hr hd hA ?_ hur hU hf hg hb ?_
  · simpa [C4] using hu
  intro W hw he h₀ hw' hf'
  exact fourth (by omega) hr hl hL hell ha hA (by simpa [C4] using hw) he h₀ hw' hf'

end CapillaryLp.DiskSpace.LLN.Oblique
