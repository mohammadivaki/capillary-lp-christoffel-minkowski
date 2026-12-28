import CapillaryLp.HolderExp
import CapillaryLp.FrechetInterior

/-! # Invertibility of the differential of the exponential -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

namespace HolderModel

variable {N : HolderModel n R α m ℝ} {w₀ w₁ : N.Even}
  {F G : N.Even → N.Even} {L : N.Even →L[ℝ] N.Even →L[ℝ] N.Even}

theorem IsExp.injective (h : IsExp N F) (hr : RangeCondition R α) : Function.Injective F := by
  intro u v he
  refine N.ext_even hr.pos fun x hx => Real.exp_injective ?_
  rw [← h.apply u x hx,← h.apply v x hx,he]

theorem IsExp.derivative (h : IsExp N F) (z v : N.Even) (hx : x ∈ disk n R) :
    N.function (fderiv ℝ F z v) x = Real.exp (N.function z x) * N.function v x := by
  let g (t : ℝ) := z + t • v
  have hg : HasDerivAt g v 0 := affine_deriv _ _
  have hs : HasFDerivAt F (fderiv ℝ F z) (g 0) := by
    rw [show g 0 = z by simp [g]]
    exact (h.smooth.differentiable (by simp) _).hasFDerivAt
  have ht := (N.atPoint ⟨x,hx⟩).hasFDerivAt.comp_hasDerivAt 0 (hs.comp_hasDerivAt 0 hg)
  have he := ((N.atPoint ⟨x,hx⟩).hasFDerivAt.comp_hasDerivAt 0 hg).exp
  rw [Function.comp_apply,show g 0 = z by simp [g],N.atPoint_apply,N.atPoint_apply] at he
  rw [← N.atPoint_apply ⟨x,hx⟩]
  refine ht.unique (he.congr_of_eventuallyEq ?_)
  filter_upwards with t
  simp only [Function.comp_apply,N.atPoint_apply,h.apply _ _ hx]

theorem IsExp.bijective (h : IsExp N F) (hr : RangeCondition R α) (z : N.Even) :
    Function.Bijective (fderiv ℝ F z) := by
  constructor
  · intro u v he
    refine N.ext_even hr.pos fun x hx => mul_left_cancel₀ (Real.exp_pos (N.function z x)).ne' ?_
    rw [← h.derivative z u hx,← h.derivative z v hx,he]
  intro v
  have hp (x : E n) (hx : x ∈ disk n R) : N.function (F z) x ≠ 0 := by
    rw [h.apply _ _ hx]
    exact (Real.exp_pos _).ne'
  obtain ⟨u,hu⟩ := N.of_even hr.low ((N.function_reg v).div (N.function_reg (F z)) hr.low hp)
    (fun x hx => by rw [N.parity v x hx,N.parity (F z) x hx])
  refine ⟨u,N.ext_even hr.pos fun x hx => ?_⟩
  rw [h.derivative _ _ hx,hu hx,← h.apply z x hx,mul_div_cancel₀ _ (hp _ hx)]

theorem IsExp.smooth_inverse (h : IsExp N F) (hr : RangeCondition R α) (z : N.Even) :
    ContDiffAt ℝ ∞ (Function.invFun F) (F z) := by
  have hi := h.bijective hr z
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ F z)
    (LinearMap.ker_eq_bot.mpr hi.1) (LinearMap.range_eq_top.mpr hi.2)
  have hd : HasFDerivAt F L.toContinuousLinearMap z :=
    (h.smooth.differentiable (by simp) z).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hc : ContDiffAt ℝ ∞ F z := h.smooth.contDiffAt
  have hv := hc.hasStrictFDerivAt hd hn
  refine (hc.to_localInverse hd hn).congr_of_eventuallyEq ?_
  filter_upwards [hv.eventually_right_inverse] with v hv'
  exact (congrArg (Function.invFun F) hv'.symm).trans
    (Function.leftInverse_invFun (h.injective hr) _)

end HolderModel

end CapillaryLp.DiskSpace

