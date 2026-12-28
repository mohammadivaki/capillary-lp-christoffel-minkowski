import CapillaryLp.ConormalRoot

/-! # The boundary inequality in Lemma 4.1 -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n k : ℕ} {R : ℝ} {u F : E n → ℝ} {x : E n}

def muSquare (R : ℝ) (x : E n) := (w x / (R * w x ^ 2)^2) • outer x x

theorem muSquare_eq (hR : 0 < R) (hx : ‖x‖ = R) : muSquare R x = normalPart x := by
  have hw := w_pos x
  apply diag_ext ((outer_psd x).isHermitian.smul (by exact star_trivial _))
    (normal_psd x).isHermitian
  intro a
  apply (div_left_inj₀ hw.ne').mp
  rw [conormal_projector hR hx,mu_metric hR,form_smul,outer_form]
  field_simp

theorem derivative_inequality {T S m a B D f r w₀ : ℝ}
    (hk : 1 ≤ k) (hm : 0 < m) (hf : 0 < f) (ht : 0 ≤ T) (hr : 0 ≤ r) (hw : 0 < w₀)
    (hl : a - n * r ≤ w₀^2 * B) (he : k * r * T ≤ m)
    (hd : D = w₀^2 * f / k * (k * (B * T + 1/w₀^2 * (r * S - m)) / m)) :
    a * (f * T / m) + r * (f * S / m) ≤ ((n:ℝ)+1) * f + D := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp := zero_lt_one.trans_le hk'
  have h₀ : r * T ≤ m := (le_mul_of_one_le_left (mul_nonneg hr ht) hk').trans
    (by rwa [← mul_assoc])
  rw [hd]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hl ht,mul_le_mul_of_nonneg_left h₀
    (Nat.cast_nonneg (α:=ℝ) n)]

/- At the maximum, T is the derivative in the direction μ ⊗ μ,
Z is the trace of the linearization, and r is the conormal radius. -/
set_option maxHeartbeats 600000 in
theorem boundary (hR : 0 < R) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hc : C3 R u) (hx : ‖x‖ = R)
    (hF : DifferentiableAt ℝ F x) (hf : 0 < F x)
    (he : ∀ y ∈ disk n R, F y ^ k = sigma k u y)
    (hm : IsMaxOn (sigma 1 u) (disk n R) x) :
    let T := rootDirection k (Hess u x) (Hess w x) (muSquare R x)
    let Z := rootDirection k (Hess u x) (Hess w x) (Hess w x)
    let r := tau (support u) x (mu R x) (mu R x)
    0 ≤ T ∧ 1 ≤ Z ∧ 0 < r ∧
    sigma 1 u x * T + r * Z ≤ ((n:ℝ)+1) * F x + R * fderiv ℝ F x (mu R x) ∧
    F x ≤ k * r * T + (n:ℝ)^2 * F x * T ^ ((k:ℝ) / ((k-1:ℕ):ℝ)) := by
  have hn : 1 ≤ n := by omega
  have hk' : 1 ≤ k := by omega
  have hx' : x ≠ 0 := norm_pos_iff.mp (by rwa [hx])
  have hy := mem_disk.mpr hx.le
  let r := D2 u x x x / D2 w x x x
  have hw := D2_w_pos x hx'
  have hr : 0 < r := div_pos (hu.pos _ hy _ hx') hw
  have hr' : D2 u x x x = r * D2 w x x x := (div_mul_cancel₀ _ hw.ne').symm
  have hh := hu.Hess_posDef hy
  have hp := Hess_w_pos x
  have h₁ := normal_first hn (Hess u x) hx'
  have ht := slot_nn hh.posSemidef hp.posSemidef (normal_psd x) k
  have ha := md_pos hh hp k
  have hf' : F x ^ k * (Hess w x).det =
      (n.choose k:ℝ) * md k (Hess u x) (Hess w x) := by
    rw [he _ hy,sigma,div_mul_cancel₀ _ hp.det_pos.ne']
    rfl
  have hf₀ : ((n.choose k:ℝ) * md k (Hess u x) (Hess w x) / (Hess w x).det)
      ^ (1 / (k:ℝ)) = F x := by
    rw [← hf',mul_div_cancel_right₀ _ hp.det_pos.ne',← Real.rpow_natCast,
      one_div,Real.rpow_rpow_inv hf.le (by positivity)]
  have hs := root_trace hk' hkn hh hp
  rw [hf₀] at hs
  dsimp only
  rw [muSquare_eq hR hx,rootDirection_eq hk' hkn hh hp,rootDirection_eq hk' hkn hh hp,
    hf₀,tau_normal hR hu hx hr']
  have hN : 1 ≤ (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  refine ⟨by positivity,(Real.one_le_rpow hN (by positivity)).trans hs,hr,?_,
    conormal_minor hk hkn hh hp (normal_psd x) h₁
      (fun _ _ hj => normal_expansion (principal hR hu hx hr') hh.isHermitian hx' hj) hf hf'⟩
  have ht' : k * r * slot k (Hess u x) (Hess w x) (normalPart x) ≤ area k u x := by
    refine le_trans (le_add_of_nonneg_right ?_) (normal_expansion (principal hR hu hx hr')
      hh.isHermitian hx' hkn).le
    exact mul_nonneg (Nat.cast_nonneg _) (slot_nn hp.posSemidef hh.posSemidef (normal_psd x) _)
  obtain ⟨B,hB⟩ := area_derivative hR hu hc hx hr'
  have h := maximum_derivative hn (hc _ hy) hy hm
  rw [hB 1 le_rfl hn,Nat.cast_one,one_mul] at h
  have hd := derivative_of_root hR hk' hkn hu (hc _ hy) hy hF hf he
  rw [hB k hk' hkn] at hd
  exact derivative_inequality hk' ha hf ht hr.le (w_pos x) (coefficient_lower hn hx' h) ht' hd

end CapillaryLp.TraceEstimate
