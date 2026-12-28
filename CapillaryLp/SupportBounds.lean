import CapillaryLp.Equation

/-! # Bounds for the horizontal gradient and a lower bound on a ball -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {M : ℝ}

theorem xy_estimate (x y : E n) : |⟪x,y⟫| ≤ ‖x‖ * ‖y‖ := by
  simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) x y

theorem dual_estimate (hR : 0 < R) (a : E n)
    (h : ∀ x ∈ disk n R, ⟪a,x⟫ ≤ M) : ‖a‖ * R ≤ M := by
  by_cases ha : a = 0
  · simpa [ha] using h 0 (zero_mem_disk n hR.le)
  have hp := norm_pos_iff.mpr ha
  have he : ‖(R / ‖a‖) • a‖ = R := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hR hp),div_mul_cancel₀ _ hp.ne']
  have ht := h _ (mem_disk.mpr he.le)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,
    show R / ‖a‖ * ‖a‖^2 = ‖a‖ * R by field_simp] at ht
  exact ht

theorem Cap.grad_bound (hu : Cap R u) (hn : 0 < n) (hR : 0 < R)
    (hm : ∀ x ∈ disk n R, u x ≤ M) (hx : x ∈ disk n R) :
    ‖gradient u x‖ * R ≤ M := by
  apply dual_estimate hR
  intro y hy
  exact (le_add_of_nonneg_right (hu.height_nn hn hx)).trans ((hu.le hx hy).trans (hm y hy))

theorem Cap.diff_bound (hu : Cap R u) (hn : 0 < n) (hR : 0 < R)
    (hm : ∀ x ∈ disk n R, u x ≤ M) (hx : x ∈ disk n R) (hy : y ∈ disk n R) :
    u x - u y ≤ M / R * ‖x-y‖ := by
  have h := hu.le hx hy
  rw [plane_point,← neg_sub x y,map_neg,← inner_gradient_left] at h
  exact (show u x - u y ≤ ⟪gradient u x,x-y⟫ by linarith).trans
    ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hR).mpr (hu.grad_bound hn hR hm hx)) (norm_nonneg _)))

theorem Cap.lipschitz (hu : Cap R u) (hn : 0 < n) (hR : 0 < R)
    (hm : ∀ x ∈ disk n R, u x ≤ M) (hx : x ∈ disk n R) (hy : y ∈ disk n R) :
    |u x - u y| ≤ M / R * ‖x-y‖ := by
  refine abs_sub_le_iff.mpr ⟨hu.diff_bound hn hR hm hx hy,?_⟩
  rw [norm_sub_rev]
  exact hu.diff_bound hn hR hm hy hx

theorem patch_subset (hx : x ∈ disk n R) :
    closedBall ((3/8:ℝ) • x) (R/8) ⊆ disk n (R/2) := by
  intro y hy
  rw [mem_closedBall,dist_eq_norm] at hy
  have h := norm_add_le (y - (3/8:ℝ) • x) ((3/8:ℝ) • x)
  rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 3/8)] at h
  rw [mem_disk]
  linarith [mem_disk.mp hx]

theorem Cap.patch (hu : Cap R u) (hn : 0 < n) (hR : 0 < R) (hx : x ∈ disk n R)
    (hm : ∀ z ∈ disk n R, u z ≤ u x)
    (hy : y ∈ closedBall ((3/8:ℝ) • x) (R/8)) : u x / 4 ≤ u y := by
  have hyy := mem_disk.mpr (le_trans (mem_disk.mp (patch_subset hx hy)) (by linarith : R/2 ≤ R))
  have he := hu.le hx hyy
  have ha := hu.height_nn hn hx
  have hb := plane_point_self u x
  have hd := (abs_le.mp (xy_estimate (gradient u x) (y-(3/8:ℝ) • x))).1
  rw [inner_sub_right,real_inner_smul_right] at hd
  rw [mem_closedBall,dist_eq_norm] at hy
  have hc := mul_le_mul_of_nonneg_left hy (norm_nonneg (gradient u x))
  change ⟪gradient u x,y⟫ + height u x ≤ u y at he
  change ⟪gradient u x,x⟫ + height u x = u x at hb
  linarith only [hu.grad_bound hn hR hm hx,he,ha,hb,hd,hc]

theorem Cap.norm_max (hu : Cap R u) (hR : 0 < R) :
    ∃ x ∈ disk n R, ∀ y ∈ disk n R, u y ≤ u x := by
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMaxOn ⟨_,zero_mem_disk n hR.le⟩ hu.reg.cont
  exact ⟨x,hx,fun _ hy => hm hy⟩

theorem Cap.dilate (hu : Cap R u) (hn : 0 < n) (hx : x ∈ disk n R)
    {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t * u x ≤ u (t • x) ∧ u (t • x) ≤ t * u x + (1-t) * u 0 := by
  have hy : t • x ∈ disk n R := by
    rw [mem_disk,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht').trans (mem_disk.mp hx)
  constructor
  · have h := hu.le hx hy
    have hl := plane_point_self u x
    unfold plane at h hl
    rw [real_inner_smul_right] at h
    change ⟪gradient u x,x⟫ + height u x = u x at hl
    change t * ⟪gradient u x,x⟫ + height u x ≤ _ at h
    rw [← hl]
    linarith only [h,mul_nonneg (sub_nonneg.mpr ht') (hu.height_nn hn hx)]
  · have h := mul_le_mul_of_nonneg_left (hu.le hy hx) ht.le
    have hl := plane_point_self u (t • x)
    unfold plane at h hl
    rw [real_inner_smul_right] at hl
    have he : (point u (t • x)).2 ≤ u 0 := hu.height_le hy
    nlinarith only [hl,h,mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht')]


end CapillaryLp

