import CapillaryLp.ConormalMinor

/-! # The linearization of the root and its derivative along the conormal -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n k : ℕ} {R : ℝ} {u F : E n → ℝ} {x : E n} {H P : Mat n}

def rootDirection (k : ℕ) (H P Y : Mat n) :=
  deriv (fun t : ℝ => ((n.choose k:ℝ) * md k (H + t • Y) P / P.det) ^ (1 / (k:ℝ))) 0

theorem rootDirection_eq (hk : 1 ≤ k) (hkn : k ≤ n) (hh : H.PosDef)
    (hp : P.PosDef) (Y : Mat n) :
    rootDirection k H P Y =
      ((n.choose k:ℝ) * md k H P / P.det) ^ (1 / (k:ℝ)) * slot k H P Y / md k H P := by
  have hm := md_pos hh hp k
  have hN : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hd := hp.det_pos
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  have h₀ : HasDerivAt (fun t : ℝ => H + t • Y) Y 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const Y).const_add H
  have he := md_hasDeriv hkn h₀ (hasDerivAt_const (0:ℝ) P)
  have h := (((he.const_mul (n.choose k:ℝ)).div_const P.det).rpow_const (p:=1/(k:ℝ))
    (Or.inl (by simp only [zero_smul,add_zero]; positivity))).deriv
  simp only [zero_smul,add_zero,map_zero,mul_zero] at h
  rw [rootDirection,h,Real.rpow_sub_one (by positivity)]
  field_simp

theorem derivative_of_root (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hc : ContDiffAt ℝ 3 u x) (hx : x ∈ disk n R)
    (hF : DifferentiableAt ℝ F x) (hf : 0 < F x)
    (he : ∀ y ∈ disk n R, F y ^ k = sigma k u y) :
    R * fderiv ℝ F x (mu R x) = w x ^ 2 * F x / k *
      ((fderiv ℝ (area k u) x x + (n+2) * (‖x‖^2 / w x^2) * area k u x) / area k u x) := by
  let m := area k u
  let N := (n.choose k:ℝ)
  let G (z : E n) := N * (w z ^ (n+2) * m z)
  have ha : DifferentiableAt ℝ m x := (cd3_area hc k).differentiableAt one_ne_zero
  have hG : DifferentiableAt ℝ G x :=
    (differentiableAt_const N).mul (((w_diff x).pow (n+2)).mul ha)
  have he' : EqOn (fun z => F z ^ k) G (disk n R) := by
    intro z hz
    change F z ^ k = G z
    rw [he z hz,sigma,det_Hess_w,div_inv_eq_mul]
    unfold G m N
    ring
  have hh : DifferentiableAt ℝ (fun z => F z ^ k) x := hF.pow _
  have hw := fderiv_line (w_diff x) x
  rw [D_w,real_inner_self_eq_norm_sq] at hw
  have hd := (fderiv_line hG x).unique
    (((hw.pow (n+2)).mul (fderiv_line ha x)).const_mul N)
  have hl := (fderiv_line hh x).unique ((fderiv_line hF x).pow k)
  simp only [Pi.pow_apply,zero_smul,add_zero,show n + 2 - 1 = n + 1 by omega,
    Nat.cast_add,Nat.cast_ofNat] at hd hl
  rw [disk_deriv_eq hR hx hh hG he',hd] at hl
  have hw' := w_pos x
  have hm : 0 < m x := area_pos hu k hx
  have hN : 0 < N := by unfold N; exact_mod_cast Nat.choose_pos hkn
  have hkp : (0:ℝ) < k := by exact_mod_cast hk
  have he₀ : F x ^ k = N * (w x ^ (n+2) * m x) := he' hx
  have h₀ : F x ^ (k-1) = N * (w x ^ (n+2) * m x) / F x := by
    rw [← he₀,eq_div_iff hf.ne',← pow_succ,Nat.sub_add_cancel hk]
  rw [h₀,pow_add (w x) n 2,pow_succ (w x) n] at hl
  rw [mu,map_smul,smul_eq_mul]
  change R * (w x ^ 2 / R * _) = _ * ((_ + _ * m x) / m x)
  field_simp at hl ⊢
  unfold m at *
  linarith only [hl]

end CapillaryLp.TraceEstimate
