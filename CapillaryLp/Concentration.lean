import CapillaryLp.Average

/-! # Concentration of the polynomial kernels at the origin -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

namespace PolynomialData

variable {m d j : ℕ} {a b : E n}

open MeasureTheory
open scoped NNReal

variable {g f : E n → ℝ} {S T : ℝ} {α K : ℝ≥0}

variable {δ ε B : ℝ}

theorem kernel_lower (n : ℕ) (hδ : 0 < δ) (hd : δ ≤ T) (j : ℕ) :
    ballVol n (δ/2) * (T^2 - (δ/2)^2)^j ≤ normalizer n T j := by
  refine integral_lower (kernel_cont n j T).continuousOn (fun _ hx => kernel_nonneg hx j)
    (closedBall_subset_closedBall (by linarith : δ/2 ≤ T)) ?_
  intro x hx
  have hh := mem_disk.mp hx
  exact pow_le_pow_left₀ (by nlinarith) (by nlinarith [norm_nonneg x] :
    T^2 - (δ/2)^2 ≤ T^2 - ‖x‖^2) _

theorem kernel_tail (n : ℕ) (hδ : 0 < δ) (hd : δ ≤ T) (B : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ballVol n T * ((T^2-δ^2)^j * B) < normalizer n T j * ε := by
  let c := T^2 - (δ/2)^2
  have hc : 0 < c := by unfold c; nlinarith
  have ha : 0 ≤ T^2 - δ^2 := by nlinarith
  have hb : T^2 - δ^2 < c := by unfold c; nlinarith
  have hl := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg ha hc.le) ((div_lt_one hc).mpr hb)
  have he := hl.const_mul (ballVol n T * B)
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (mul_pos (ballVol_pos n (half_pos hδ)) hε))]
    with j hj
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos hc j)] at hj
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (kernel_lower n hδ hd j) hε.le)
  unfold c at hj
  linarith only [hj]

theorem average_error (hf : Continuous f) (hb : ∀ y, |f y| ≤ B) (hT : 0 < T)
    (hε : 0 < ε) (hδ : 0 < δ) (hd : δ ≤ T)
    (he : ∀ z : E n, ‖z‖ < δ → |f (x-z) - f x| < ε) (j : ℕ) :
    |average T j f x - f x| * normalizer n T j ≤
      normalizer n T j * ε + ballVol n T * ((T^2 - δ^2)^j * (2*B)) := by
  have hn := normalizer_pos n hT j
  have hi : IntegrableOn (fun z => kernel T j z * f (x-z)) (disk n T) volume :=
    ((kernel_cont n j T).mul (hf.comp (continuous_const.sub continuous_id))).continuousOn.integrableOn_compact
      (disk_compact n T)
  have hh : IntegrableOn (fun z => kernel T j z * f x) (disk n T) volume :=
    ((kernel_cont n j T).continuousOn.mul continuousOn_const).integrableOn_compact (disk_compact n T)
  have h : |∫ z in disk n T, kernel T j z * f (x-z) - kernel T j z * f x| ≤
      normalizer n T j * ε + ballVol n T * ((T^2 - δ^2)^j * (2*B)) := by
    refine kernel_estimate j ?_
    intro z hz
    rw [← mul_sub,abs_mul,abs_of_nonneg (kernel_nonneg hz _)]
    have hB := (abs_nonneg _).trans (hb x)
    have h0 : 0 ≤ T^2-δ^2 := by nlinarith
    rcases lt_or_ge ‖z‖ δ with hl|hl
    · exact (mul_le_mul_of_nonneg_left (he _ hl).le (kernel_nonneg hz j)).trans
        (le_add_of_nonneg_right (by positivity))
    · have h1 : kernel T j z ≤ (T^2-δ^2)^j :=
        pow_le_pow_left₀ (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (mem_disk.mp hz) _))
          (by nlinarith) _
      have h2 : |f (x-z) - f x| ≤ 2*B := (abs_sub _ _).trans (by linarith [hb (x-z),hb x])
      exact (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans
        (le_add_of_nonneg_left (mul_nonneg (kernel_nonneg hz _) hε.le))
  rw [integral_sub hi hh,integral_mul_const] at h
  rw [← abs_of_pos hn,← abs_mul,abs_of_pos hn,sub_mul,average,div_mul_cancel₀ _ hn.ne',
    mul_comm (f x)]
  exact h

theorem average_tendsto (hf : Continuous f) (hb : ∀ y, |f y| ≤ B)
    (hT : 0 < T) (x : E n) : Tendsto (fun j => average T j f x) atTop (𝓝 (f x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d,hd,he⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := x)) (ε/2) (half_pos hε)
  let δ := min d T
  have hδ : 0 < δ := lt_min hd hT
  have hc (z : E n) (hz : ‖z‖ < δ) : |f (x-z) - f x| < ε/2 := by
    rw [← Real.dist_eq]
    exact he (by simpa [dist_eq_norm] using hz.trans_le (min_le_left d T))
  filter_upwards [kernel_tail n hδ (min_le_right d T) (2*B) (half_pos hε)] with j hj
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_right _ (normalizer_pos n hT j).le
  linarith only [hj,average_error hf hb hT (half_pos hε) hδ (min_le_right d T) hc j]

end PolynomialData


end CapillaryLp

