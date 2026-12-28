import CapillaryLp.LLNIndex
import CapillaryLp.LLNSign

/-! # The initial index, excision and continuation in Section 6 -/
noncomputable section

open Set Metric Filter Topology Dynamics

namespace CapillaryLp.LLN

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} {E : ℝ × X → Y} {J : Y →L[ℝ] Z} {P : X → X →L[ℝ] Z}
    {p q : ℝ} {x x₀ : X} {D : X →L[ℝ] Y}

theorem normalized_iso (hi : (P x₀).IsInvertible) (hj : J.IsInvertible)
    (hd : D.IsInvertible) : (normalized J P x₀ ∘L D).IsInvertible := by
  obtain ⟨B,hB⟩ := hi.inverse
  obtain ⟨A,hA⟩ := hj
  obtain ⟨C,hC⟩ := hd
  exact ⟨(C.trans A).trans B,by rw [normalized,← hB,← hA,← hC]; rfl⟩

namespace Homotopy
variable [CompleteSpace X] (h : Homotopy E J P U p)
include h

theorem initial_index (hp : 1 ≤ p) (hx : x₀ ∈ U) (hz : E (1,x₀) = 0)
    (hu : ∀ x ∈ U, E (1,x) = 0 → x = x₀)
    (hd : HasFDerivAt (fun x => E (1,x)) D x₀) (hi : D.IsInvertible) :
    degree E J P U 1 = 1 ∨ degree E J P U 1 = -1 := by
  have hm := left_mem_Icc.mpr hp
  have ha := h.slice hm
  let L := ContinuousLinearMap.id ℝ X - normalized J P x₀ ∘L D
  have hf : HasFDerivAt (fun x => fixedMap E J P (1,x)) L x₀ := by
    have H := (ContinuousLinearMap.id ℝ X).hasFDerivAt (x:=x₀) |>.sub
      (derivative_formula (J:=J) h.isOpen hx h.cont h.iso hz hd)
    simpa [L,Φ,fixedMap,Pi.sub_def] using H
  have hn : Function.Injective (ContinuousLinearMap.id ℝ X - L) := by
    rw [show ContinuousLinearMap.id ℝ X - L = normalized J P x₀ ∘L D from sub_sub_cancel _ _]
    exact (normalized_iso (h.iso _ (subset_closure hx)) h.aux hi).injective
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp h.isOpen x₀ hx
  have hk := ha.2.2.1.of_isClosed_subset isClosed_closure (closure_mono (image_mono hb))
  have hl := isCompact_closure_fderiv_image_of_isCompact hr hk hf
  obtain ⟨s,hs,_,h₁⟩ := leraySchauderIndex_eq_linear_of_hasFDerivAt hr (ha.2.1.mono hb)
    hk ((h.fixed (subset_closure hx)).mpr hz) hf hl hn
  have ht := half_pos hs
  obtain ⟨hsub,_,_,he⟩ := h₁ (s/2) ⟨ht,half_lt_self hs⟩
  have hm' : {x ∈ U | fixedMap E J P (1,x) = x} ⊆ ball x₀ (s/2) := by
    rintro x ⟨hx',hx''⟩
    rw [hu x hx' ((h.fixed (subset_closure hx')).mp hx'')]
    exact mem_ball_self ht
  unfold degree
  rw [leraySchauderIndex_excision ha isOpen_ball (hsub.trans hb) hm',he]
  exact linear_sign ht ((isCompactOperator_iff_exists_mem_nhds_isCompact_closure_image _).mpr
    ⟨_,closedBall_mem_nhds _ zero_lt_one,hl⟩) hn

end Homotopy

end CapillaryLp.LLN
