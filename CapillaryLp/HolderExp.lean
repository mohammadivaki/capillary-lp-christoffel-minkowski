import CapillaryLp.HolderProduct

/-! # The exponential on an even Hölder space -/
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

theorem exp_evaluation [CompleteSpace X] (A : X →L[ℝ] X) (p : X →L[ℝ] ℝ)
    (e : X) (c : ℝ) (he : p e = 1) (h : ∀ z, p (A z) = c * p z) :
    p (NormedSpace.exp A e) = Real.exp c := by
  let L : (X →L[ℝ] X) →L[ℝ] ℝ := p ∘L ContinuousLinearMap.apply ℝ X e
  have hh (i : ℕ) : p ((A ^ i) e) = c ^ i := by
    induction i with
    | zero =>
      rw [pow_zero,pow_zero]
      exact he
    | succ i ih =>
      rw [pow_succ',pow_succ']
      change p (A ((A ^ i) e)) = _
      rw [h,ih]
  have hs := NormedSpace.expSeries_summable (𝕂:=ℝ) A
  simp only [NormedSpace.expSeries_apply_eq] at hs
  change L (NormedSpace.exp A) = Real.exp c
  rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum ℝ,NormedSpace.exp_eq_tsum ℝ,L.map_tsum hs]
  apply tsum_congr
  intro i
  rw [map_smul]
  exact congrArg ((i.factorial:ℝ)⁻¹ • ·) (hh i)

theorem exp_end_smooth (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    ContDiff ℝ ∞ (NormedSpace.exp : (X →L[ℝ] X) → (X →L[ℝ] X)) :=
  contDiff_iff_contDiffAt.mpr fun x => (NormedSpace.exp_analytic (𝕂:=ℝ) x).contDiffAt

structure IsExp (N : HolderModel n R α m ℝ) (F : N.Even → N.Even) : Prop where
  smooth : ContDiff ℝ ∞ F
  apply : ∀ z x, x ∈ disk n R → N.function (F z) x = Real.exp (N.function z x)

set_option maxHeartbeats 600000 in
theorem exp_exists (N : HolderModel n R α m ℝ) (hr : RangeCondition R α) :
    ∃ F, IsExp N F := by
  obtain ⟨B,hB⟩ := N.bilinear hr
  obtain ⟨e,he⟩ := N.of_even hr.low (regular_smooth hr.high.le
    (f:=fun _ => (1:ℝ)) (fun _ _ => contDiffAt_const) m) (fun _ _ => rfl)
  let F (z : N.Even) := NormedSpace.exp (B z) e
  have hs := ((exp_end_smooth N.Even).comp B.contDiff).clm_apply (contDiff_const (c:=e))
  refine ⟨F,hs,fun z x hx => ?_⟩
  rw [← N.atPoint_apply ⟨x,hx⟩]
  refine exp_evaluation (B z) (N.atPoint ⟨x,hx⟩) e (N.function z x)
    ((N.atPoint_apply _ _).trans (he hx)) ?_
  intro v
  rw [N.atPoint_apply,N.atPoint_apply,hB _ _ hx]

end HolderModel

end CapillaryLp.DiskSpace

