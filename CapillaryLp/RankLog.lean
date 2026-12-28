import CapillaryLp.RankSphere

/-! # The conormal logarithmic derivatives in Theorem 5.1 -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp

variable {n k : ℕ} {R d : ℝ} {u f ψ : E n → ℝ} {x a b : E n}

namespace RankEquation

/-- The prescribed function recovered from the structural datum. -/
def prescription (k : ℕ) (d : ℝ) (f : E n → ℝ) (x : E n) :=
  support f x ^ (-((1+d)*k))

/-- The right hand side for the spherical k-th root. -/
def sphericalRhs (d : ℝ) (f u : E n → ℝ) (x : E n) := w x / powerRatio d f u x

theorem prescription_eq {φ : E n → ℝ} {q : ℝ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hp : 0 < φ x) :
    prescription k ((q-1)/k) (lift (transform k q φ)) x = φ x := by
  have hk' : (0:ℝ) < k := by exact_mod_cast (show 0 < k from hk)
  have he : 0 < q + k - 1 := by linarith
  rw [prescription,support_lift,transform,← Real.rpow_mul hp.le,
    show -(1/(q+k-1)) * (-((1+(q-1)/k)*k)) = 1 by field_simp; ring,Real.rpow_one]

theorem sphericalRhs_pos (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    0 < sphericalRhs d f u x := div_pos (w_pos x) (h.rhs_pos hx)

theorem sphericalRhs_eq (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    sphericalRhs d f u x = support u x ^ d * prescription k d f x ^ (1/(k:ℝ)) := by
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k from h.degree)
  have hp := h.pos _ hx
  have hf := h.data.pos _ hx
  have hw := w_pos x
  rw [prescription,← Real.rpow_mul (support_pos h.data.pos _ hx).le,
    show -((1+d)*k)*(1/(k:ℝ)) = -(1+d) by field_simp,
    sphericalRhs,powerRatio,support,support,Real.div_rpow hp.le hw.le,Real.div_rpow hf.le hw.le,
    Real.rpow_neg hp.le,Real.rpow_neg hf.le,Real.rpow_neg hw.le,Real.rpow_add hw,Real.rpow_one]
  have h₁ := Real.rpow_pos_of_pos hw d
  have h₂ := Real.rpow_pos_of_pos hp d
  have h₃ := Real.rpow_pos_of_pos hf (1+d)
  field_simp

theorem sphericalRhs_cd (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    ContDiffAt ℝ 2 (sphericalRhs d f u) x :=
  (w_cd2 x).div (h.rhs_cd hx) (h.rhs_pos hx).ne'

theorem log_derivative (hc : DifferentiableAt ℝ ψ x) (hp : 0 < ψ x) (v : E n) :
    fderiv ℝ (fun y => Real.log (ψ y)) x v = fderiv ℝ ψ x v / ψ x := by
  rw [fderiv.log hc hp.ne',div_eq_inv_mul]
  rfl

theorem log_prescription (h : RankEquation R k d f u) (hx : x ∈ disk n R) (a : E n) :
    fderiv ℝ (fun y => Real.log (prescription k d f y)) x a =
      -((1+d)*k) * (fderiv ℝ (support f) x a / support f x) := by
  have hc := cd2_diff (support_cd2 (h.data.reg _ hx))
  have hp := support_pos h.data.pos _ hx
  have he : (fun y => Real.log (prescription k d f y)) =ᶠ[𝓝 x]
      fun y => -((1+d)*k) * Real.log (support f y) := by
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with y hy
    exact Real.log_rpow hy _
  rw [he.fderiv_eq,← log_derivative hc hp]
  exact congrArg (fun L : E n →L[ℝ] ℝ => L a)
    (((hc.hasFDerivAt.log hp.ne').const_smul (-((1+d)*k))).fderiv.trans
      (congrArg (-((1+d)*k) • ·) (hc.hasFDerivAt.log hp.ne').fderiv.symm))

theorem log_rhs (h : RankEquation R k d f u) (hx : ‖x‖ = R) :
    fderiv ℝ (fun y => Real.log (sphericalRhs d f u y)) x (mu R x) =
      d * R⁻¹ + fderiv ℝ (fun y => Real.log (prescription k d f y)) x (mu R x) / k := by
  have hm := mem_disk.mpr hx.le
  have hc := cd2_diff (support_cd2 (h.data.reg _ hm))
  have hu := cd2_diff (support_cd2 (h.reg.c3.c2 _ hm))
  have hp := support_pos h.data.pos _ hm
  have hv := support_pos h.pos _ hm
  let ψ := fun y => Real.log (prescription k d f y)
  have he : EqOn (fun y => Real.log (sphericalRhs d f u y))
      (fun y => d * Real.log (support u y) + (1/(k:ℝ)) * ψ y) (disk n R) := by
    intro y hy
    have hp' : 0 < prescription k d f y :=
      Real.rpow_pos_of_pos (support_pos h.data.pos _ hy) _
    have hv' := support_pos h.pos _ hy
    dsimp only [ψ]
    rw [h.sphericalRhs_eq hy,Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hv',Real.log_rpow hp']
  have hr : fderiv ℝ (support u) x (mu R x) = R⁻¹ * support u x := by
    rw [mu_iff h.radius hu,lift_support]
    exact h.convex.robin _ hx
  have hψ : DifferentiableAt ℝ ψ x :=
    (hc.rpow_const (Or.inl hp.ne')).log (Real.rpow_pos_of_pos hp _).ne'
  have hg := ((hu.hasFDerivAt.log hv.ne').const_smul d).add
    (hψ.hasFDerivAt.const_smul (1/(k:ℝ)))
  have ht := (cd2_diff (h.sphericalRhs_cd hm)).log (h.sphericalRhs_pos hm).ne'
  rw [disk_deriv_eq h.radius hm ht hg.differentiableAt he,hg.fderiv]
  change d * ((support u x)⁻¹ * fderiv ℝ (support u) x (mu R x)) +
    (1/(k:ℝ)) * fderiv ℝ ψ x (mu R x) = d * R⁻¹ + fderiv ℝ ψ x (mu R x) / k
  rw [hr,inv_mul_eq_div,mul_div_cancel_right₀ _ hv.ne']
  ring

theorem log_rhs_iff (h : RankEquation R k d f u) (hx : ‖x‖ = R) :
    -R⁻¹ ≤ fderiv ℝ (fun y => Real.log (sphericalRhs d f u y)) x (mu R x) ↔
      -((1+d)*k) * R⁻¹ ≤ fderiv ℝ (fun y => Real.log (prescription k d f y)) x (mu R x) := by
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k from h.degree)
  rw [h.log_rhs hx,← sub_le_iff_le_add',le_div_iff₀ hk]
  ring_nf

theorem log_prescription_iff (h : RankEquation R k d f u) (hx : ‖x‖ = R) :
    -((1+d)*k) * R⁻¹ ≤ fderiv ℝ (fun y => Real.log (prescription k d f y)) x (mu R x) ↔
      fderiv ℝ (support f) x (mu R x) ≤ R⁻¹ * support f x := by
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k from h.degree)
  have hd := h.exponent
  have hm := mem_disk.mpr hx.le
  rw [h.log_prescription hm,neg_mul,neg_mul,neg_le_neg_iff,
    mul_le_mul_iff_right₀ (by positivity : 0 < (1+d) * (k:ℝ)),
    div_le_iff₀ (support_pos h.data.pos _ hm)]

theorem log_rim (h : RankEquation R k d f u) (hx : ‖x‖ = R) :
    -R⁻¹ ≤ fderiv ℝ (fun y => Real.log (sphericalRhs d f u y)) x (mu R x) := by
  have hd := cd2_diff (support_cd2 (h.data.reg _ (mem_disk.mpr hx.le)))
  rw [h.log_rhs_iff hx,h.log_prescription_iff hx,mu_le_iff h.radius hd,lift_support]
  exact h.data.boundary _ hx

theorem sphericalRhs_rim (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (hb : -R⁻¹ ≤ fderiv ℝ (fun y => Real.log (sphericalRhs d f u y)) x (mu R x)) :
    0 ≤ fderiv ℝ (sphericalRhs d f u) x (mu R x) + R⁻¹ * sphericalRhs d f u x := by
  have hm := mem_disk.mpr hx.le
  rw [log_derivative (cd2_diff (h.sphericalRhs_cd hm)) (h.sphericalRhs_pos hm),
    le_div_iff₀ (h.sphericalRhs_pos hm),neg_mul] at hb
  exact neg_le_iff_add_nonneg.mp hb

theorem conormal_log_phi {q θ : ℝ} {φ : E n → ℝ}
    (h : RankEquation (Real.tan θ) k ((q-1)/k) (lift (transform k q φ)) u)
    (hq : 1 ≤ q) (hc : ContinuousAt φ x) (hp : 0 < φ x) (hx : ‖x‖ = Real.tan θ) :
    -Real.cot θ ≤ fderiv ℝ (fun y => Real.log
      (sphericalRhs ((q-1)/k) (lift (transform k q φ)) u y)) x (mu (Real.tan θ) x) ↔
      -(k+q-1) * Real.cot θ ≤ fderiv ℝ (fun y => Real.log (φ y)) x (mu (Real.tan θ) x) := by
  have he : (fun y => Real.log (prescription k ((q-1)/k) (lift (transform k q φ)) y))
      =ᶠ[𝓝 x] fun y => Real.log (φ y) := by
    filter_upwards [hc.eventually (lt_mem_nhds hp)] with y hy
    exact congrArg Real.log (prescription_eq h.degree hq hy)
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k from h.degree)
  rw [show Real.cot θ = (Real.tan θ)⁻¹ by
        rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div],
      h.log_rhs_iff hx,he.fderiv_eq,show (1+(q-1)/k)*k = k+q-1 by field_simp; ring]

/-- The structural boundary condition on φ is equivalent to
∇_μ log φ ≥ −(k + q − 1) cot θ. -/
theorem log_phi_iff {q θ : ℝ} {φ : E n → ℝ}
    (h : RankEquation (Real.tan θ) k ((q-1)/k) (lift (transform k q φ)) u)
    (hq : 1 ≤ q) (hc : ContinuousAt φ x) (hp : 0 < φ x) (hx : ‖x‖ = Real.tan θ) :
    -(k+q-1) * Real.cot θ ≤ fderiv ℝ (fun y => Real.log (φ y)) x (mu (Real.tan θ) x) ↔
      fderiv ℝ (transform k q φ) x (mu (Real.tan θ) x) ≤ Real.cot θ * transform k q φ x := by
  have he : (fun y => Real.log (prescription k ((q-1)/k) (lift (transform k q φ)) y))
      =ᶠ[𝓝 x] fun y => Real.log (φ y) := by
    filter_upwards [hc.eventually (lt_mem_nhds hp)] with y hy
    exact congrArg Real.log (prescription_eq h.degree hq hy)
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k from h.degree)
  rw [show Real.cot θ = (Real.tan θ)⁻¹ by
        rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div],
      ← he.fderiv_eq,← show (1+(q-1)/k)*k = k+q-1 by field_simp; ring,
      h.log_prescription_iff hx,support_lift]

end RankEquation

end CapillaryLp
