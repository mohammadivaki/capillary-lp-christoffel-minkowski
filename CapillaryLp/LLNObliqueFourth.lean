import CapillaryLp.LLNObliqueRecovery

/-! # Fourth derivatives for the homogeneous Robin condition -/
noncomputable section
open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN.Oblique

variable {ι : Type} {n : ℕ} {R l L : ℝ} {α : ℝ≥0}
    {A : ι → E n → DualMat n} {U : ι → E n → ℝ}

theorem fourth (hn : 0 < n) (hr : RangeCondition R α) (hl : 0 < l) (hL : l ≤ L)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x))
    (ha : ∀ i, ContDiff ℝ 2 (A i)) (hA : UniformRegular R α 2 A)
    (hu : ∀ i, C4 R (U i)) (hur : ∀ i, Regular R α 4 (U i))
    (hb : ∀ i, Robin R (U i)) (hU : UniformRegular R α 3 U)
    (hf : UniformRegular R α 2 (principalTrace A U)) : UniformRegular R α 4 U := by
  have hc := fun i => (hu i).c3.c2
  refine recover hr hl hell hA hc hU ?_ hf
  intro a
  have hv := dir_tangent R a
  have hw (i : ι) : C3 R (fieldD (dir R a) U i) :=
    fun x hx => ((hu i x hx).fderiv_right (m:=3) (by norm_num)).clm_apply
      ((hv.reg x hx).of_le (by simp))
  have he (i : ι) : Regular R α 3 (fieldD (dir R a) U i) :=
    ((hur i).grad hr.pos (hc i)).ap (regular_smooth hr.high.le hv.reg 3) hr.low
  exact third hn hr hl hL hell ha hA.down hw he
    (fun i => hv.robin hr.pos (hc i) (hb i)) (uniform_field hr hc hU hv.reg)
    (field_trace hr ha hA (fun i => (hu i).c3) hU hf hv.reg)

end CapillaryLp.DiskSpace.LLN.Oblique
