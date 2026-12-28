import CapillaryLp.LLNKernelScale
import CapillaryLp.LLNObliqueAlgebra

/-! # The product rule for the contracted Hessian -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

namespace Kernel

variable {α : ℝ≥0}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {B : E n → X →L[ℝ] ℝ} {F : E n → X}

theorem apply_second (hb : ContDiffAt ℝ 2 B x) (hf : ContDiffAt ℝ 2 F x) (a : E n) :
    D2 (fun z => B z (F z)) x a a = B x (D2V F x a a) +
      fderiv ℝ B x a (fderiv ℝ F x a) +
      (fderiv ℝ B x a (fderiv ℝ F x a) + D2V B x a a (F x)) := by
  have hd := D2V_line (hb.clm_apply hf) a a
  have he := ((fderiv_line (cd2_diff hb) a).clm_apply (D2V_line hf a a)).add
    ((D2V_line hb a a).clm_apply (fderiv_line (cd2_diff hf) a))
  simp only [zero_smul,add_zero] at he
  rw [add_comm (B x _),add_comm (fderiv ℝ B x a _) (D2V B _ _ _ _)]
  refine hd.unique (he.congr_of_eventuallyEq ?_)
  have ht : Tendsto (fun t : ℝ => x + t • a) (𝓝 0) (𝓝 x) := by
    simpa using (line_deriv x a 0).continuousAt.tendsto
  filter_upwards [ht.eventually (hb.eventually (by simp)),
    ht.eventually (hf.eventually (by simp))] with t hb' hf'
  rw [fderiv_clm_apply (cd2_diff hb') (cd2_diff hf')]
  rfl

theorem trace_lap (ha : ContDiffAt ℝ 2 A x) (hu : ContDiffAt ℝ 4 u x)
    (s : ℝ) (hi : P₁ A (s^2) u x = 0) :
    lap (linearOp A u) x - s^2 * linearOp A u x =
      ∑ j : Fin n,
        (fderiv ℝ A x (e j) (matOf n (D3 u x (e j))) +
          (fderiv ℝ A x (e j) (matOf n (D3 u x (e j))) +
            D2V A x (e j) (e j) (Hess u x))) := by
  have he (j : Fin n) : D2 (linearOp A u) x (e j) (e j) =
      A x (matOf n (D4 u x (e j) (e j))) +
        (fderiv ℝ A x (e j) (matOf n (D3 u x (e j))) +
          (fderiv ℝ A x (e j) (matOf n (D3 u x (e j))) +
            D2V A x (e j) (e j) (Hess u x))) := by
    have hh : D2V (Hess u) x (e j) (e j) = matOf n (D4 u x (e j) (e j)) :=
      CapillaryLp.D2_linear (matOf n) (cd4_D2 hu) _ _
    have ht := apply_second ha (cd4_Hess hu) (e j)
    erw [D_Hess (cd4_to3 hu),hh,add_assoc] at ht
    exact ht
  rw [P₁_fourth hu,sub_eq_zero] at hi
  rw [lap]
  simp_rw [he]
  rw [Finset.sum_add_distrib,hi,linearOp,add_sub_cancel_left]

theorem trace_boundary (ha : ContDiffAt ℝ 2 A x) (hu : ContDiffAt ℝ 4 u x)
    (hb : P₂ R A u x = 0) :
    fderiv ℝ (linearOp A u) x (outward R x) = fderiv ℝ A x (outward R x) (Hess u x) := by
  unfold linearOp
  erw [fderiv_clm_apply (cd2_diff ha) (cd2_diff (cd4_Hess hu))]
  change A x (fderiv ℝ (Hess u) x (outward R x)) + _ = _
  unfold P₂ at hb
  erw [D_Hess (cd4_to3 hu),hb,zero_add]
  rfl

end Kernel

end CapillaryLp.DiskSpace.LLN
