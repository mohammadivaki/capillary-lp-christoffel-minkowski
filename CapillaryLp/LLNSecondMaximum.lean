import CapillaryLp.LLNSecond
import CapillaryLp.LLNKernelOblique

/-! # Injectivity for positive Robin coefficient -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

open HolderModel

variable {α : ℝ≥0} {M : HolderModel n R α 4 ℝ} {D : HolderModel n R α 2 ℝ}
    {H : HolderModel n R α 3 ℝ} {l L d c : ℝ}

theorem second_kernel (hn : 2 ≤ n) (hR : 0 < R) (hd : 0 < d)
    (hl : 0 < l) (hell : ∀ x ∈ disk n R, EllipticBounds l L (A x))
    (hu : C2 R u) (hf : EqOn (linearOp A u) 0 (disk n R))
    (hg : ∀ z, ‖z‖ = R → fderiv ℝ u z (d • z) + u z = 0)
    (hx : x ∈ disk n R) : u x = 0 := by
  have hn' (s : ℝ) : 0 ≤ s * u x := by
    have ht : Tendsto (fun t : ℝ => -((0:ℝ) + d*t*R^2 + t*(R^2/2))) (𝓝[>] 0) (𝓝 0) := by
      simpa using (show Continuous (fun t : ℝ => -((0:ℝ) + d*t*R^2 + t*(R^2/2))) by
        fun_prop).continuousWithinAt (x:=0) (s:=Ioi 0) |>.tendsto
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    refine Kernel.weighted_lower hn hR hl hell hd hu ht ?_ ?_ hx
    · intro z hz
      rw [show A z (Hess u z) = 0 from hf hz,mul_zero]
      exact mul_pos ht hl
    intro z hz
    rw [hg _ hz,mul_zero,neg_zero]
  linarith only [hn' 1,hn' (-1)]

theorem IsSecond.inj {B : M.Even →L[ℝ] Input D H} (hB : IsSecond A d 1 B)
    (hn : 2 ≤ n) (hr : RangeCondition R α) (hd : 0 < d)
    (hl : 0 < l) (hell : ∀ x ∈ disk n R, EllipticBounds l L (A x)) :
    Function.Injective B := by
  apply (injective_iff_map_eq_zero _).mpr
  intro s hs
  have hi := hB.first s _ (rep4 hr s) (rep_eq hr s)
  have he := hB.second s _ (rep4 hr s) (rep_eq hr s)
  rw [hs] at hi he
  have hf : EqOn (linearOp A (rep M hr s)) 0 (disk n R) := by
    intro z hz
    rw [← hi hz]
    change D.function 0 z = 0
    rw [← D.atPoint_apply ⟨z,hz⟩,map_zero]
  have hg (z : E n) (hz : ‖z‖ = R) :
      fderiv ℝ (rep M hr s) z (d • z) + rep M hr s z = 0 := by
    simpa using (he ⟨z,hz⟩).symm
  apply M.ext_even hr.pos
  intro x hx
  rw [rep_eq hr s hx,second_kernel hn hr.pos hd hl hell (rep4 hr s).c3.c2 hf hg hx,
    ← M.atPoint_apply ⟨x,hx⟩,map_zero]

end CapillaryLp.DiskSpace.LLN
