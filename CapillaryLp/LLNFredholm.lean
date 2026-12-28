import CapillaryLp.LLNSign
import CapillaryLp.Coercivity

/-! # Invertibility by compact perturbation and by continuation -/
noncomputable section

open Set Metric Filter Topology Dynamics

namespace CapillaryLp.LLN

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} {E : ℝ × X → Y} {J : Y →L[ℝ] Z} {P : X → X →L[ℝ] Z}
    {p q : ℝ} {x x₀ : X} {D : X →L[ℝ] Y}
variable [CompleteSpace X] [CompleteSpace Y]

theorem compact_perturbation {B : X →L[ℝ] Y} (hb : B.IsInvertible)
    (hc : IsCompactOperator (B - D)) (hi : Function.Injective D) : D.IsInvertible := by
  let L := B.inverse ∘L (B - D)
  have hl : IsCompactOperator L := hc.clm_comp B.inverse
  have he (v : X) : (1 - L) v = B.inverse (D v) := by
    change v - B.inverse (B v - D v) = _
    rw [map_sub,hb.inverse_apply_self,sub_sub_cancel]
  have hu : IsUnit (1 - L) := by
    rcases hl.hasEigenvalue_or_mem_resolventSet (one_ne_zero : (1 : ℝ) ≠ 0) with h | h
    · obtain ⟨v,hv⟩ := h.exists_hasEigenvector
      have hh : L v = v := by simpa using hv.apply_eq_smul
      have hz := he v
      change v - L v = _ at hz
      rw [hh,sub_self] at hz
      exact (hv.2 (hi (hb.inverse.injective (by rw [map_zero,map_zero,hz])))).elim
    · simpa [spectrum.mem_resolventSet_iff] using h
  obtain ⟨A,hA⟩ := hu.exists_right_inv
  refine ContinuousLinearMap.isInvertible_iff_bijective.mpr ⟨hi,fun y => ⟨A (B.inverse y),?_⟩⟩
  apply hb.inverse.injective
  rw [← he]
  exact DFunLike.congr_fun hA (B.inverse y)

omit [CompleteSpace X] [CompleteSpace Y] in
theorem coercive (hi : Function.Injective D)
    (hb : ∃ C : ℝ, ∀ x : {x : X // ‖D x‖ ≤ 1}, ‖x.val‖ ≤ C) :
    ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * ‖D x‖ := by
  obtain ⟨C,hC⟩ := hb
  refine ⟨C,fun x => ?_⟩
  by_cases hx : D x = 0
  · simp [hi (hx.trans (map_zero D).symm)]
  have hz : ‖D (‖D x‖⁻¹ • x)‖ ≤ 1 := by
    rw [map_smul,norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have he : ‖‖D x‖⁻¹ • x‖ ≤ C := hC ⟨_,hz⟩
  rwa [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),inv_mul_le_iff₀
    (norm_pos_iff.mpr hx),mul_comm] at he

theorem along_segment {B : X →L[ℝ] Y} (hb : B.IsInvertible)
    (hc : ∀ t ∈ Icc (0:ℝ) 1, ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * ‖((1-t) • B + t • D) x‖)
    (hi : Function.Injective D) : D.IsInvertible := by
  let L (t : ℝ) := (1-t) • B + t • D
  have hd : ContinuousOn L (Icc 0 1) := by unfold L; fun_prop
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_forall_norm_le_mul_norm_apply hd hc
  have hs : Function.Surjective (L 0) := by simpa [L] using hb.surjective
  have he := (isPreconnected_Icc.surjective_iff_of_forall_norm_le hd hC
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)).mp hs
  exact ContinuousLinearMap.isInvertible_iff_bijective.mpr ⟨hi,by simpa [L] using he⟩

end CapillaryLp.LLN
