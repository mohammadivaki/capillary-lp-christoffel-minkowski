import CapillaryLp.InitialSphere
import CapillaryLp.FrechetResult

/-! # Lemma 6.1 for the initial equation of the degree homotopy -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n k : ℕ} {R p : ℝ} {α : ℝ≥0} {u φ : E n → ℝ}

open Wide CapillaryLp.DiskSpace.LLN

variable {θ : ℝ} {M : HolderModel n (Real.tan θ) α 4 ℝ}
    {N : HolderModel n (Real.tan θ) α 2 ℝ}
    {J : HolderModel n (Real.tan θ) α 3 ℝ} {O : Operators M N k} {z₀ : M.Even}

/-- The second order part and the two lower order terms after stereographic projection. -/
theorem InitialSphere.stereo (hk : k ≤ n) {x : E n} (hu : ContDiffAt ℝ 2 u x)
    {s : E n → ℝ} (hs : ContDiffAt ℝ 2 s (changeChart x)) :
    InitialSphere.linearization k (support u) (s ∘ changeChart) x =
      sigmaOperator k u x (chartHessian x (s (changeChart x))
        (fderiv ℝ s (changeChart x)) (Hess s (changeChart x))) := by
  rw [InitialSphere.chart hk hu (hs.comp x ((changeChart_smooth x).of_le (by simp))),
    linearOp,hessian_lift_chart hs]

/-- At q = 1 the derivative of the prescribed power vanishes.
The remaining pair is the isomorphism of Lemma 6.1 for m = 4. -/
theorem FamilySystem.initial_iso (F : FamilySystem O J p φ)
    (U : HolderModel n (radius θ) α 4 ℝ) (V : HolderModel n (radius θ) α 2 ℝ)
    (W : HolderModel n (radius θ) α 3 ℝ) (G : HolderModel n (radius θ) α 0 ℝ)
    (hθ : Acute θ) (h : Background (Real.tan θ) k u)
    (hu : Solves (Real.tan θ) k 1 (psi k p φ 1) u)
    (he : EqOn (M.function z₀) (support u) (disk n (Real.tan θ))) :
    (F.linearization 1 z₀).IsInvertible := by
  have h₂ := h.stereo_second hθ O.range V G
  have hi := (h.upgrade_second O.range h₂).full O.range
    (sigmaOperator_data O.range.pos h.smooth h.even k)
  obtain ⟨L,hL⟩ := hi.spherical M N J O.range
  have hl : F.linearization 1 z₀ = L.toContinuousLinearMap := by
    refine ContinuousLinearMap.ext fun z => ?_
    obtain ⟨s,hs,_,_,hs',hv'⟩ := stereoPull_rep M U hθ O.range.low O.range.high.le z
    have hc : ContDiff ℝ 2 s := hs.of_le (by norm_num)
    have hv : C2 (Real.tan θ) (s ∘ changeChart) := fun x _ =>
      hc.contDiffAt.comp x ((changeChart_smooth x).of_le (by simp))
    obtain ⟨hi',hb⟩ := hL z (s ∘ changeChart) hv hv'
    refine Prod.ext (N.ext_even O.range.pos ?_) (J.boundary_ext fun x => ?_)
    · refine (F.initial_interior h.high.le hu he hv hv').trans ?_
      intro x hx
      rw [InitialSphere.stereo h.high.le (hu.cap.reg x hx) hc.contDiffAt,
        ← hessian_lift_chart hc.contDiffAt]
      exact hi' hx
    refine Eq.trans ?_ (hb x)
    change J.boundaryAt x (F.boundary z) = _
    have hx := mem_disk.mpr x.property.le
    have hz := mem_disk.mpr (toStereoRim hθ x).property.le
    have hr := radius_pos (of_acute hθ)
    have hs₂ : C2 (radius θ) s := fun _ _ => hc.contDiffAt
    rw [← stereoTrace_changeChart J W hθ O.range.low O.range.high.le,
      stereoTrace_robin hθ O.range.low O.range.high.le U W F,
      U.grad_eq hr (by decide) hs' hs₂ hz,hs' hz,boundary_spherical O.range.pos (hv.diff hx),
      fderiv_comp _ (hc.differentiable (by simp) _)
        ((changeChart_smooth x.val).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply,changeChart_mu hθ x.property,
      show (Real.tan θ)⁻¹ = Real.cot θ by
        rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]]
    rfl
  rw [hl]
  exact ContinuousLinearMap.isInvertible_iff_bijective.mpr L.bijective

end CapillaryLp.DiskSpace
