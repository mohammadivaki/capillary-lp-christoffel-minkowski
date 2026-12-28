import CapillaryLp.Product
import CapillaryLp.Extrema
import CapillaryLp.MdOrder

/-! # The Hessian at a stationary minimum on a closed ball -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

theorem second_nonneg_right {f g : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt g a 0)
    (hg : g 0 = 0) (hf : ∀ᶠ t in 𝓝 0, HasDerivAt f (g t) t)
    (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), f 0 ≤ f t) : 0 ≤ a := by
  by_contra! h
  have he := (hd.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)).eventually (gt_mem_nhds h)
  obtain ⟨b,hb,hb'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (he.and (hm.and (hf.filter_mono nhdsWithin_le_nhds)))
  have hf' (t : ℝ) (ht : t ∈ Icc 0 b) : HasDerivAt f (g t) t := by
    rcases ht.1.eq_or_lt with rfl|ht'
    · exact hf.self_of_nhds
    · exact (hb' (show t ∈ Ioc 0 b from ⟨ht',ht.2⟩)).2.2
  obtain ⟨c,hc,hc'⟩ := exists_hasDerivAt_eq_slope f g hb
    (fun t ht => (hf' t ht).continuousAt.continuousWithinAt)
    (fun t ht => hf' t (Ioo_subset_Icc_self ht))
  have hs : slope g 0 c < 0 := (hb' (Ioo_subset_Ioc_self hc)).1
  rw [slope_def_field,hg,sub_zero,sub_zero] at hs
  have hfb : f 0 ≤ f b := (hb' (right_mem_Ioc.mpr hb)).2.1
  exact hs.not_ge (div_nonneg (hc'.symm ▸ div_nonneg (sub_nonneg.mpr hfb)
    (sub_nonneg.mpr (le_of_lt hb))) hc.1.le)

theorem second_nonneg_line (hu : ContDiffAt ℝ 2 u x) (hd : fderiv ℝ u x = 0)
    {a : E n} (hm : ∀ᶠ t in 𝓝[>] (0:ℝ), u x ≤ u (x+t • a)) :
    0 ≤ D2 u x a a := by
  apply second_nonneg_right (f := fun t => u (x + t • a)) (D2V_line hu a a)
  · simp [hd]
  · have ht : Tendsto (fun t : ℝ => x + t • a) (𝓝 0) (𝓝 x) := by
      simpa using (line_deriv x a 0).continuousAt.tendsto
    exact (ht.eventually (hu.eventually (by simp))).mono fun _ ht => along_deriv (cd2_diff ht)
  · simpa only [zero_smul,add_zero] using hm

theorem inward_line (hx : x ∈ disk n R) {a : E n} (ha : ⟪x,a⟫ < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), x + t • a ∈ disk n R := by
  have ht : Tendsto (fun t : ℝ => 2 * ⟪x,a⟫ + t * ‖a‖^2) (𝓝[>] 0) (𝓝 (2*⟪x,a⟫)) := by
    simpa using (show Continuous (fun t : ℝ => 2 * ⟪x,a⟫ + t * ‖a‖^2) by
      fun_prop).continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
  filter_upwards [ht.eventually (gt_mem_nhds (by linarith : 2*⟪x,a⟫ < 0)),
    self_mem_nhdsWithin] with t ht ht'
  change 0 < t at ht'
  change 2*⟪x,a⟫ + t * ‖a‖^2 < 0 at ht
  have he : ‖x+t • a‖^2 < ‖x‖^2 := by
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht']
    linarith only [mul_neg_of_pos_of_neg ht' ht]
  exact mem_disk.mpr ((lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) he).le.trans (mem_disk.mp hx))

theorem min_second (hR : 0 < R) (hu : ContDiffAt ℝ 2 u x) (hx : x ∈ disk n R)
    (hd : fderiv ℝ u x = 0) (hm : ∀ y ∈ disk n R, u x ≤ u y) (a : E n) :
    0 ≤ D2 u x a a := by
  rcases (mem_disk.mp hx).lt_or_eq with hi|hr
  · have ht : Tendsto (fun t : ℝ => x + t • a) (𝓝[>] 0) (𝓝 x) := by
      simpa using (line_deriv x a 0).continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
    exact second_nonneg_line hu hd ((ht.eventually (closedBall_mem_nhds_of_mem
      (show x ∈ ball (0 : E n) R by simpa [mem_ball]))).mono fun _ hy => hm _ hy)
  have he (v : E n) (hv : ⟪x,v⟫ < 0) : 0 ≤ D2 u x v v :=
    second_nonneg_line hu hd ((inward_line hx hv).mono fun _ hy => hm _ hy)
  rcases lt_trichotomy ⟪x,a⟫ 0 with hl|hz|hg
  · exact he a hl
  · have hc : Continuous (fun t : ℝ => D2 u x (a-t • x) (a-t • x)) := by fun_prop
    have ht : Tendsto (fun t : ℝ => D2 u x (a-t • x) (a-t • x)) (𝓝[>] 0)
        (𝓝 (D2 u x a a)) := by
      simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht
    apply he
    rw [inner_sub_right,hz,real_inner_smul_right,real_inner_self_eq_norm_sq,hr]
    exact sub_neg.mpr (mul_pos ht (pow_pos hR _))
  · simpa using he (-a) (by rwa [inner_neg_right,neg_lt_zero])

theorem min_psd (hR : 0 < R) (hu : ContDiffAt ℝ 2 u x) (hx : x ∈ disk n R)
    (hd : fderiv ℝ u x = 0) (hm : ∀ y ∈ disk n R, u x ≤ u y) :
    (Hess u x).PosSemidef := by
  refine psd_form (Matrix.isHermitian_hessianMatrix hu) fun a => ?_
  rw [form_Hess hu]
  exact min_second hR hu hx hd hm a


end CapillaryLp

