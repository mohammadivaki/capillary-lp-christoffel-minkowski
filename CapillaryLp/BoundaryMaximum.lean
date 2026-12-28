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

/-- At a boundary maximum, the outward conormal derivative of σ₁ is
nonnegative. The coefficient B occurs in the conormal derivative of the area density. -/
theorem trace_conormal_derivative (hR : 0 < R) (hn : 1 ≤ n)
    (hu : Cap R u) (hc : ContDiffAt ℝ 3 u x) (hx : ‖x‖ = R)
    (hm : IsMaxOn (sigma 1 u) (disk n R) x) {B r : ℝ}
    (hB : fderiv ℝ (area 1 u) x x + (n+2) * (‖x‖^2 / w x^2) * area 1 u x =
      B * slot 1 (Hess u x) (Hess w x) (normalPart x) +
        1/w x^2 * (r * slot 1 (Hess u x) (Hess w x) (Hess w x) - area 1 u x)) :
    0 ≤ fderiv ℝ (sigma 1 u) x (mu R x) ∧
    R * fderiv ℝ (sigma 1 u) x (mu R x) = w x^2 * B + n*r - sigma 1 u x := by
  have hx' : x ≠ 0 := norm_pos_iff.mp (by rwa [hx])
  have hy := mem_disk.mpr hx.le
  have hw := w_pos x
  have hm' := area_pos hu 1 hy
  have hd := (Hess_w_pos x).det_pos
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hp : 0 < sigma 1 u x := by rw [sigma,Nat.choose_one_right]; positivity
  have hσ : DifferentiableAt ℝ (sigma 1 u) x := by
    have he : sigma 1 u = fun z => n * area 1 u z * w z ^ (n+2) := by
      funext z
      rw [sigma,Nat.choose_one_right,det_Hess_w,div_inv_eq_mul]
    rw [he]
    exact ((differentiableAt_const (n:ℝ)).mul
      ((cd3_area hc 1).differentiableAt one_ne_zero)).mul ((w_diff x).pow _)
  have he := derivative_of_root hR le_rfl hn hu hc hy hσ hp (fun _ _ => pow_one _)
  constructor
  · have hh := min_radial_nonpos hσ.neg hy (fun _ hz => neg_le_neg (hm hz))
    rw [fderiv_neg] at hh
    change -fderiv ℝ (sigma 1 u) x x ≤ 0 at hh
    rw [neg_nonpos] at hh
    rw [mu,map_smul,smul_eq_mul]
    exact mul_nonneg (by positivity) hh
  rw [he,hB,slot_right le_rfl hn,Nat.sub_self,md_zero,sigma,Nat.choose_one_right,
    Nat.cast_one,div_one]
  have h₀ := normal_first hn (Hess u x) hx'
  field_simp
  linear_combination w x ^ 2 * B * h₀

theorem derivative_inequality {T S m a B D f r w₀ d : ℝ}
    (hR : 0 < R) (hk : 1 ≤ k) (hm : 0 < m) (hf : 0 < f)
    (ht : 0 ≤ T) (hr : 0 ≤ r) (hw : 0 < w₀)
    (hl : R * d = w₀^2 * B + n * r - a) (he : k * r * T ≤ m)
    (hd : R * D = w₀^2 * f / k * (k * (B * T + 1/w₀^2 * (r * S - m)) / m)) :
    (f * T / m) * d ≤ R⁻¹ * (((n:ℝ)+1) * f - a * (f * T / m) - (f * S / m) * r) + D := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp := zero_lt_one.trans_le hk'
  have h₀ : r * T ≤ m := (le_mul_of_one_le_left (mul_nonneg hr ht) hk').trans
    (by rwa [← mul_assoc])
  apply le_of_mul_le_mul_left _ hR
  rw [mul_add,mul_inv_cancel_left₀ hR.ne',hd,← mul_assoc, mul_comm R, mul_assoc,hl]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₀ (Nat.cast_nonneg (α:=ℝ) n)]

/-- At the boundary the trace of the linearization is ∑ F^{ii} in the
orthonormal eigenbasis of τ with first vector μ. -/
theorem trace_diagonal (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = R)
    (hk : 1 ≤ k) (hkn : k ≤ n) (B : RankEquation.RimFrame u x) :
    rootDirection k (Hess u x) (Hess w x) (Hess w x) =
      ∑ i, rootDirection k (Hess u x) (Hess w x)
        (w x • outer (B.dual R i) (B.dual R i)) := by
  have hp := Hess_w_pos x
  have hh := hu.Hess_posDef (mem_disk.mpr hx.le)
  have he (i : Option (RankEquation.TangentIndex x)) :
      form (Hess w x) (B.dir R i) (B.dir R i) = w x := by
    have hu' := B.unit hR hx i
    rw [metric_eq,div_eq_iff (w_pos x).ne',one_mul] at hu'
    rw [form_Hess (w_cd2 x),hu']
  simp_rw [rootDirection_eq hk hkn hh hp,map_smul,smul_eq_mul]
  rw [B.slot_sum hR hu.reg hu.robin hx hk hkn hp.isHermitian, Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he,mul_comm _ (w x)]

/- At the maximum, T is the derivative in the direction μ ⊗ μ,
Z is the trace of the linearization, and r is the conormal radius. -/
set_option maxHeartbeats 600000 in
theorem boundary (hR : 0 < R) (hk : 2 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hc : C3 R u) (hx : ‖x‖ = R)
    (hF : DifferentiableAt ℝ F x) (hf : 0 < F x)
    (he : ∀ y ∈ disk n R, F y ^ k = sigma k u y)
    (hm : IsMaxOn (sigma 1 u) (disk n R) x) {b : ℝ} (hb : F x ≤ b)
    (B : RankEquation.RimFrame u x) :
    let T := rootDirection k (Hess u x) (Hess w x) (muSquare R x)
    let Z := ∑ i, rootDirection k (Hess u x) (Hess w x)
      (w x • outer (B.dual R i) (B.dual R i))
    let r := tau (support u) x (mu R x) (mu R x)
    let c₂ := k * b ^ (k-1)
    let d := (k:ℝ) / ((k-1:ℕ):ℝ)
    0 < T ∧ (n.choose k:ℝ) ^ (1 / (k:ℝ)) ≤ Z ∧ 0 < r ∧
    0 ≤ T * fderiv ℝ (sigma 1 u) x (mu R x) ∧
    T * fderiv ℝ (sigma 1 u) x (mu R x) ≤
      R⁻¹ * (((n:ℝ)+1) * F x - sigma 1 u x * T - Z * r) + fderiv ℝ F x (mu R x) ∧
    sigma k u x ≤ c₂ * r * T + ((n:ℝ)^2 * c₂ ^ d) * T ^ d := by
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
  have hex (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ n) :=
    normal_expansion (principal hR hu hx hr') hh.isHermitian hx' hj
  have ht := minor_pos hh hp (normal_psd x) h₁ hex (by omega : k-1 < n)
  rw [Nat.sub_add_cancel hk'] at ht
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
  rw [← trace_diagonal hR hu hx hk' hkn B,muSquare_eq hR hx,
    rootDirection_eq hk' hkn hh hp,rootDirection_eq hk' hkn hh hp,
    hf₀,tau_normal hR hu hx hr']
  obtain ⟨B,hB⟩ := area_derivative hR hu hc hx hr'
  have h := hB 1 le_rfl hn
  rw [Nat.cast_one,one_mul] at h
  obtain ⟨hd₁,he₁⟩ := trace_conormal_derivative hR hn hu (hc _ hy) hx hm h
  refine ⟨by positivity,hs,hr,mul_nonneg (by positivity) hd₁,?_,?_⟩
  · have ht' : k * r * slot k (Hess u x) (Hess w x) (normalPart x) ≤ area k u x := by
      refine le_trans (le_add_of_nonneg_right ?_) (hex k hk' hkn).le
      exact mul_nonneg (Nat.cast_nonneg _) (slot_nn hp.posSemidef hh.posSemidef (normal_psd x) _)
    have hd := derivative_of_root hR hk' hkn hu (hc _ hy) hy hF hf he
    rw [hB k hk' hkn] at hd
    exact derivative_inequality hR hk' ha hf ht.le hr.le (w_pos x) he₁ ht' hd
  rw [← he x hy]
  exact conormal_minor hk hkn hh hp (normal_psd x) h₁ hex hr hf hf' hb

end CapillaryLp.TraceEstimate
