import CapillaryLp.FrozenOperator

/-! # Reflection and uniqueness for the shifted Robin problem -/

noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal ContDiff

namespace CapillaryLp.DiskSpace.Background

variable {n k : ℕ} {R d : ℝ} {u v w₀ f g : E n → ℝ}

/-- The interior and boundary operators commute with reflection.
No parity assumption on the test function is needed. -/
theorem shifted_reflection (h : Background R k u) (hR : 0 < R)
    (hv : C2 R v) (d : ℝ) :
    EqOn (shiftedSigma k d u (fun x => v (-x))) (fun x => shiftedSigma k d u v (-x))
      (disk n R) ∧ ∀ x, ‖x‖ = R → boundaryOp (conormalFactor R) (fun y => v (-y)) x =
        boundaryOp (conormalFactor R) v (-x) := by
  let T : E n →L[ℝ] E n := -(ContinuousLinearMap.id ℝ _)
  have ht (x : E n) : T x = -x := rfl
  have hm (x : E n) (hx : x ∈ disk n R) : T x ∈ disk n R := by simpa [ht] using hx
  have hd := sigmaOperator_data hR h.smooth h.even k
  constructor
  · intro x hx
    have hh : Hess (fun y => v (-y)) x = Hess v (-x) := by
      change Hess (v ∘ T) x = _
      ext i j
      rw [Hess_apply,Hess_apply,D2_comp (hv _ (hm x hx)) T.contDiff.contDiffAt]
      have he : fderiv ℝ (⇑T) = fun _ => T := funext fun _ => T.hasFDerivAt.fderiv
      simp [D2V,he,ht]
    simp only [shiftedSigma,linearOp,hh,hd.even _ hx,← jetValue_hess,jetValue,sigmaFactor,
      w_neg,h.even x hx,hess_even hR h.cap.reg h.even hx,
      hess_even hR (w_reg n R) (fun y _ => w_neg y) hx]
  intro x hx
  change boundaryOp (conormalFactor R) (v ∘ T) x = _
  rw [boundaryOp,boundaryOp,fderiv_comp _ (hv.diff (hm x (mem_disk.mpr hx.le))) T.differentiableAt,
    T.hasFDerivAt.fderiv,ContinuousLinearMap.comp_apply,hd.parity _ (mem_disk.mpr hx.le)]
  rfl

/-- For a strictly positive shift the kernel theorem holds without evenness. -/
theorem shifted_unique (h : Background R k u) (hR : 0 < R)
    (hd : 0 < d) (hk : d < k) (hv : C2 R v) (hw : C2 R w₀)
    (hi : EqOn (shiftedSigma k d u v) (shiftedSigma k d u w₀) (disk n R))
    (hb : ∀ x, ‖x‖ = R → boundaryOp (conormalFactor R) v x =
      boundaryOp (conormalFactor R) w₀ x) : EqOn v w₀ (disk n R) := by
  have hc : C2 R (v-w₀) := fun _ hx => (hv _ hx).sub (hw _ hx)
  have hr : Robin R (v-w₀) := by
    intro x hx
    have hm := mem_disk.mpr hx.le
    have hh := hb x hx
    rw [boundaryOp,boundaryOp,mul_right_inj' (show conormalFactor R x ≠ 0 from
      (div_pos (w_pos _) hR).ne')] at hh
    rw [fderiv_sub (hv.diff hm) (hw.diff hm)]
    change fderiv ℝ v x x - fderiv ℝ w₀ x x = v x - w₀ x
    linarith
  have hz : EqOn (v-w₀) 0 (disk n R) := by
    apply linear_kernel_positive hR h.low h.high.le h.cap h.pos (model_cap n R) hc hr hd hk
    intro x hx
    apply (mul_eq_zero.mp (show sigmaFactor k x * _ = 0 from ?_)).resolve_left
      (sigmaFactor_pos h.high.le x).ne'
    rw [← shifted_formula h.high.le,shiftedSigma,linearOp,Hess_sub (hv _ hx) (hw _ hx),map_sub,
      Pi.sub_apply]
    have he := hi hx
    simp only [shiftedSigma,linearOp] at he
    linear_combination he
  exact fun _ hx => sub_eq_zero.mp (hz hx)

/-- For even data the unique shifted solution is even. -/
theorem shifted_even (h : Background R k u) (hR : 0 < R) (hd : 0 < d) (hk : d < k)
    (hv : C2 R v) (hf : EvenOn R f) (hg : EvenOn R g)
    (hi : EqOn (shiftedSigma k d u v) f (disk n R))
    (hb : ∀ x, ‖x‖ = R → boundaryOp (conormalFactor R) v x = g x) :
    EvenOn R v := by
  obtain ⟨hl,ht⟩ := h.shifted_reflection hR hv d
  have hc : C2 R (fun x => v (-x)) := fun x hx =>
    (hv (-x) (by simpa using hx)).comp x contDiffAt_id.neg
  refine h.shifted_unique hR hd hk hc hv ?_ ?_
  · intro x hx
    exact (hl hx).trans ((hi (show -x ∈ disk n R by simpa using hx)).trans
      ((hf _ hx).trans (hi hx).symm))
  intro x hx
  rw [ht x hx,hb (-x) (by simpa using hx),hg x (mem_disk.mpr hx.le),hb x hx]

end CapillaryLp.DiskSpace.Background
