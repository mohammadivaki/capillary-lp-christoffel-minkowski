import CapillaryLp.JetBound

/-! # A supremum bound from the Hölder seminorm of the Hessian -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {ι : Type} {U : ι → E n → ℝ} {M K : ℝ≥0}
variable {V : ι → E n → ℝ}

variable {a b : E n} {u : E n → ℝ}

theorem second_somewhere (hR : 0 < R) (hu : C2 R u)
    (hg : ∀ x ∈ disk n R, ‖fderiv ℝ u x‖ ≤ M) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ x ∈ disk n R, ‖D2 u x a b‖ ≤ (M+M:ℝ) / R := by
  let f (t : ℝ) := fderiv ℝ u (0+t • a) b
  let g (t : ℝ) := D2 u (0+t • a) a b
  have hm (t : ℝ) (ht : t ∈ Icc 0 R) : 0+t • a ∈ disk n R := by
    rw [zero_add,mem_disk,norm_smul,ha,mul_one,Real.norm_of_nonneg ht.1]
    exact ht.2
  have hd (t : ℝ) (ht : t ∈ Icc 0 R) : HasDerivAt f (g t) t :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp_hasDerivAt t
      ((hu.diffD (hm _ ht)).hasFDerivAt.comp_hasDerivAt t (line_deriv 0 a t))
  have hf (t : ℝ) (ht : t ∈ Icc 0 R) : ‖f t‖ ≤ M := by
    simpa [f,hb] using (fderiv ℝ u (0+t • a)).le_of_opNorm_le (hg _ (hm t ht)) b
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g hR
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  refine ⟨_,hm t (Ioo_subset_Icc_self ht),?_⟩
  change ‖g t‖ ≤ _
  rw [he,sub_zero,norm_div,Real.norm_of_nonneg hR.le]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add
    (hf R (right_mem_Icc.mpr hR.le)) (hf 0 (left_mem_Icc.mpr hR.le)))) hR.le

theorem hessian_uniform (hR : 0 < R) (hc : ∀ i, C2 R (V i))
    (hd : Uniform α (fun i => fderiv ℝ (V i)) (disk n R))
    (hh : ∀ i, HolderOnWith K α (D2 (V i)) (disk n R)) :
    Uniform α (fun i => D2 (V i)) (disk n R) := by
  obtain ⟨_,M,hm⟩ := hd
  let B : ℝ := K * (2*R) ^ (α:ℝ) + (M+M:ℝ)/R
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨K,⟨B,hB⟩,fun i => ⟨hh i,fun x hx => ?_⟩⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hB
  intro a ha
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hB
  intro b hb
  obtain ⟨y,hy,he⟩ := second_somewhere hR (hc i) (hm i).2 ha hb
  have hxy : dist x y ≤ 2*R := by
    linarith [dist_triangle_right x y 0,mem_closedBall.mp hx,mem_closedBall.mp hy]
  have hg := (hh i).dist_le hx hy
  rw [dist_eq_norm] at hg
  have hp := (D2 (V i) x - D2 (V i) y).le_opNorm₂ a b
  rw [ha,hb,mul_one,mul_one] at hp
  have hp' : ‖D2 (V i) x a b - D2 (V i) y a b‖ ≤ K * (2*R) ^ (α:ℝ) :=
    hp.trans (hg.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hxy α.coe_nonneg) K.coe_nonneg))
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hp' he)

end CapillaryLp.DiskSpace

