import CapillaryLp.GeometricSteiner

/-! # The cap and the remaining normal directions -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory Steiner
open scoped ENNReal

variable {K : Solid (n+1)} {z p : Space n} {S : Set (E n)} {k j : ℕ} {r : ℝ}

variable {f g : E n → ℝ} {e : E n → E (n+1)} {W : Set (E (n+1))}

variable {q d : E (n+1)} {a b : ℝ}

theorem vertical_unit (n : ℕ) : ‖vertical n‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [vertical,ambient_norm_sq]
  simp

theorem direction_vertical (x : E n) : ⟪direction x,vertical n⟫ = (w x)⁻¹ :=
  vertical_component (normal x)

theorem minus_vertical_outside (n : ℕ) (R : ℝ) : -vertical n ∉ normalCap n R := by
  rintro ⟨x,_,he⟩
  have hh : 0 < ⟪direction x,vertical n⟫ := by rw [direction_vertical]; exact inv_pos.mpr (w_pos x)
  rw [he,inner_neg_left,real_inner_self_eq_norm_sq,vertical_unit] at hh
  norm_num at hh

theorem direction_smul (x : E n) : w x • direction x = ambient n (x,1) := by
  rw [direction,← map_smul]
  simp [normal,smul_inv_smul₀ (w_pos x).ne',mul_inv_cancel₀ (w_pos x).ne']

theorem normal_cases (hR : 0 < R) (d : E (n+1)) :
    (∃ b : ℝ, 0 ≤ b ∧ d = b • (-vertical n)) ∨
    (∃ x ∈ disk n R, ∃ a b : ℝ, 0 < a ∧ 0 ≤ b ∧ (0 < b → ‖x‖ = R) ∧
      d = a • direction x - b • vertical n) := by
  obtain ⟨⟨y,c⟩,rfl⟩ := (ambient n).surjective d
  let t := max c (‖y‖ / R)
  have hc : c ≤ t := le_max_left _ _
  have hy : ‖y‖ / R ≤ t := le_max_right _ _
  have hy' := (div_le_iff₀ hR).mp hy
  by_cases ht : 0 < t
  · right
    let x := t⁻¹ • y
    have hx : ‖x‖ = ‖y‖ / t := by
      unfold x
      rw [norm_smul,Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
    refine ⟨x,mem_disk.mpr (by rw [hx,div_le_iff₀ ht,mul_comm]; exact hy'),
      t*w x,t-c,mul_pos ht (w_pos x),sub_nonneg.mpr hc,?_,?_⟩
    · intro h
      have hh : t = ‖y‖ / R := max_eq_right (le_of_not_ge (fun h' =>
        (sub_pos.mp h).ne (max_eq_left h').symm))
      rw [hx,div_eq_iff ht.ne',hh]
      field_simp
    · rw [mul_smul,direction_smul,vertical,← map_smul,← map_smul,← map_sub]
      exact congrArg (ambient n) (Prod.ext (by simp [x,smul_inv_smul₀ ht.ne'])
        (by simp))
  · left
    have ht' : t ≤ 0 := le_of_not_gt ht
    have he : y = 0 := norm_le_zero_iff.mp
      (hy'.trans (mul_nonpos_of_nonpos_of_nonneg ht' hR.le))
    refine ⟨-c,neg_nonneg.mpr (hc.trans ht'),?_⟩
    rw [he,neg_smul,smul_neg,neg_neg,vertical,← map_smul]
    simp

end CapillaryLp

