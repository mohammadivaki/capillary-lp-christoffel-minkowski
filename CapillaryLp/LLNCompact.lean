import CapillaryLp.LLNRemainder
import CapillaryLp.LLNPower

/-! # Joint compactness in Section 6, including the boundary equations -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open Wide HolderModel
open CapillaryLp.LLN

variable {ι : Type} {n k : ℕ} {θ δ c C p q r t : ℝ} {α : ℝ≥0}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}
    {H : HolderModel n (Real.tan θ) α 3 ℝ} {O : Operators M N k}
    {U : HolderModel n (radius θ) α 4 ℝ} {V : HolderModel n (radius θ) α 2 ℝ}
    {W : HolderModel n (radius θ) α 3 ℝ} {G : HolderModel n (radius θ) α 0 ℝ}
    {L : HolderModel n (radius θ) α 1 ℝ}
    {D : Input V W →L[ℝ] Output G L} {Q : M.Even → U.Even →L[ℝ] Output G L}
    {φ u v : E n → ℝ} {F : FamilySystem O H p φ}

variable (F : FamilySystem O H p φ) {hθ : Acute θ}
    (hD : IsJ D) (hQ : FrozenFamily O hθ C c δ t Q)
include hD hQ

set_option maxHeartbeats 600000 in
theorem principal_compact :
    IsCompact (closure (principalPart F hθ D Q '' closure (O.domain C c δ))) := by
  let S := closure (O.domain C c δ)
  let Y (i : S) := principalPart F hθ D Q i.val
  let e := transfer O U hθ
  have hr := stereoRange O hθ
  let w (i : S) := rep U hr (e i.val)
  have hc (i : S) : C4 (radius θ) (w i) := rep4 hr _
  have he (i : S) : EqOn (U.function (e i.val)) (w i) (disk n (radius θ)) := rep_eq hr _
  have hv (i : S) := transfer_eq hθ (s:=i.val) (he i)
  have hb (i : S) : ‖e i.val‖ ≤ ‖e.toContinuousLinearMap‖ * C :=
    (e.toContinuousLinearMap.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (Operators.closed_bounds i.property).1 (norm_nonneg _))
  have hu : UniformRegular (radius θ) α 4 w := uniform_rep hr (s:=fun i : S => e i.val) hb
  have hi := S₁_remainder_regular O hθ hc hv hu t
  have hi' := UniformRegular.compact_range
    ((hi.congr (F':=fun i => G.function (Y i).1)
      (fun i => (principal_first F hθ hD hQ i.property (hc i) (he i)).symm)).even_total
      G hr (z:=fun i => (Y i).1))
  have hx (i : S) := principal_edge F hθ hD hQ i.property (hc i) (he i)
  have hj := S₂_remainder_regular O hθ hc hv hu
  have hj' := UniformRegular.compact_range (hj.trace_total L hr
    (z:=fun i => (Y i).2.1) (fun i x => congrArg Prod.fst (hx i x)))
  obtain ⟨B,hB,hb'⟩ := uniform_boundary_cancellation hθ hc hu t
  have hk' := UniformRegular.compact_range (hB.trace_total L hr
    (z:=fun i => (Y i).2.2)
    (fun i x => (congrArg Prod.snd (hx i x)).trans (hb' i _ x.2).symm))
  have ht := hi'.prod (hj'.prod hk')
  refine ht.of_isClosed_subset isClosed_closure (closure_minimal ?_ ht.isClosed)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨subset_closure ⟨⟨z,hz⟩,rfl⟩,subset_closure ⟨⟨z,hz⟩,rfl⟩,subset_closure ⟨⟨z,hz⟩,rfl⟩⟩

theorem remainder_compact (hc : 0 < c) (hφ : Admissible θ k p φ) :
    IsCompact (closure (remainder F.equation (chartJ O H hθ D) (chartP O hθ Q) ''
      (Icc 1 p ×ˢ closure (O.domain C c δ)))) := by
  have hp := power_compact_closure F hc hφ.smooth hφ.pos hφ.even C δ
  let J := chartJ O H hθ D
  let f (z : Output G L × N.Even) := z.1 - J (z.2,0)
  have ht := ((principal_compact F hD hQ).prod hp).image (f:=f) (by unfold f; fun_prop)
  refine ht.of_isClosed_subset isClosed_closure (closure_minimal ?_ ht.isClosed)
  rintro _ ⟨⟨q,s⟩,hs,rfl⟩
  refine ⟨(principalPart F hθ D Q s,F.power (q,s)),⟨subset_closure ⟨s,hs.2,rfl⟩,
    subset_closure ⟨(q,s),hs,rfl⟩⟩,?_⟩
  change J (O.S s,F.boundary s) - chartP O hθ Q s s - J (F.power (q,s),0) =
    J (O.S s - F.power (q,s),F.boundary s) - chartP O hθ Q s s
  rw [sub_right_comm,← map_sub,show (O.S s,F.boundary s) - (F.power (q,s),(0:H.Boundary)) =
    (O.S s - F.power (q,s),F.boundary s) by simp]

theorem K_compact (hc : 0 < c) (hφ : Admissible θ k p φ) :
    IsCompact (closure (K F.equation (chartJ O H hθ D) (chartP O hθ Q) ''
      (Icc 1 p ×ˢ closure (O.domain C c δ)))) := by
  let f (z : (Output G L →L[ℝ] M.Even) × Output G L) := z.1 z.2
  have ht := (hQ.inverses.prod (remainder_compact F hD hQ hc hφ)).image
    (f:=f) (continuous_fst.clm_apply continuous_snd)
  refine ht.of_isClosed_subset isClosed_closure (closure_minimal ?_ ht.isClosed)
  rintro _ ⟨z,hz,rfl⟩
  exact ⟨((chartP O hθ Q z.2).inverse,remainder F.equation (chartJ O H hθ D) (chartP O hθ Q) z),
    ⟨subset_closure ⟨z.2,hz.2,rfl⟩,subset_closure ⟨z,hz,rfl⟩⟩,rfl⟩

end CapillaryLp.DiskSpace.LLN
