import CapillaryLp.RankTensor
import CapillaryLp.RankMeridian

/-! # The conormal derivative in a null direction -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u f : E n → ℝ} {x a : E n} {k : ℕ} {d : ℝ}

open Matrix
open scoped Matrix.Norms.Elementwise

namespace RankEquation

/-- At a zero conormal radius, the tangential derivatives cancel the Hessian term.
The remaining coefficient is the third normal derivative. -/
theorem radial_identity (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (he : D2 u x x x = 0) :
    fderiv ℝ (Hess u) x x + Hess u x = (D3 u x x x x / R^4) • outer x x := by
  have hm := mem_disk.mpr hx.le
  have hc := h.reg.c3 _ hm
  have hR := h.radius
  let A := fderiv ℝ (Hess u) x x + Hess u x - (D3 u x x x x / R^4) • outer x x
  have hz (a : E n) : form A a a = 0 := by
    obtain ⟨b,t,hb,rfl⟩ := split_radial hR hx a
    have hd := h.convex.derivative_cross hR hx he hb
    unfold A
    rw [form_sub,form_add,form_smul,outer_form,form_Hess (cd3_to2 hc),
      form_D_Hess hc,split_bil hd ((D3_right hc _ _ _).trans hd),
      split_D2 hR h.reg.c3.c2 h.convex.robin hx hb,robin_tangent hR h.reg.c3 h.convex.robin hx hb,
      he,inner_add_right,hb,real_inner_smul_right,real_inner_self_eq_norm_sq,hx]
    field_simp
    ring
  have hs : A.IsHermitian := ((D_Hess_symm hc x).add (h.psd hm).isHermitian).sub
    ((outer_psd x).isHermitian.smul (by simp [IsSelfAdjoint]))
  have hp := psd_form hs fun a => (hz a).ge
  apply sub_eq_zero.mp
  change A = 0
  ext i j
  have hf := inner_act A (e j) (e i)
  rw [null_act hp (hz _),inner_zero_left] at hf
  simpa [form,e,Matrix.mulVec,dotProduct] using hf.symm

/-- The contraction of F^{ij} with τ by homogeneity. -/
theorem euler (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    linear k u x (tauMat (support u) x) = sphericalRhs d f u x := by
  have hw := w_pos x
  have hp := h.rhs_pos hx
  rw [h.linear_eq hx,h.value_eq hx,tauMat_eq (support_cd2 (h.reg.c3.c2 _ hx)),
    lift_support,map_smul,smul_eq_mul,lin_self h.degree h.dim.le (h.level _ hx),
    h.eqn _ hx,sphericalRhs]
  field_simp

/-- At a zero conormal radius, the tangential block of ∇_μ τ equals
−cot θ times the tangential block of τ and the mixed components vanish. -/
theorem conormal_decomposition (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (he : D2 u x x x = 0) :
    conormalMatrix R (support u) x + R⁻¹ • tauMat (support u) x =
      tauDerivative (support u) x (mu R x) (mu R x) • normalTensor R x := by
  have hw := w_pos x
  have hR := h.radius
  have ht : R / w x + R⁻¹ * (w x)⁻¹ = w x / R := by
    field_simp
    linarith only [(w_sq x).trans (by rw [hx])]
  rw [h.conormalMatrix_eq hx he,h.conormal_radial hx he,normalTensor_eq hR,
    tauMat_eq (support_cd2 (h.reg.c3.c2 _ (mem_disk.mpr hx.le))),lift_support,smul_smul,
    add_assoc,← add_smul,ht,← smul_add,h.radial_identity hx he,smul_smul,smul_smul]
  congr 1
  field_simp

theorem rhs_conormal (h : RankEquation R k d f u) (hx : ‖x‖ = R) :
    fderiv ℝ (sphericalRhs d f u) x (mu R x) + R⁻¹ * sphericalRhs d f u x =
      w x ^ 3 / (R * powerRatio d f u x ^ 2) *
        (powerRatio d f u x - fderiv ℝ (powerRatio d f u) x x) := by
  have hm := mem_disk.mpr hx.le
  have hp := h.rhs_pos hm
  have hg := (fderiv_line (w_diff x) x).div (fderiv_line (cd2_diff (h.rhs_cd hm)) x)
    (by simpa using hp.ne')
  simp only [zero_smul,add_zero] at hg
  have hd := (fderiv_line (cd2_diff (h.sphericalRhs_cd hm)) x).unique hg
  have hw := w_pos x
  have hR := h.radius
  rw [mu,map_smul,smul_eq_mul,hd,D_w,real_inner_self_eq_norm_sq,hx,sphericalRhs]
  field_simp
  ring_nf
  nlinarith only [congrArg (fun z => z * powerRatio d f u x)
    ((w_sq x).trans (by rw [hx]))]

/-- Differentiate F(τ) = f in the conormal direction at a zero conormal radius. -/
theorem differentiated_boundary (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (he : D2 u x x x = 0) :
    linear k u x (conormalMatrix R (support u) x) =
      fderiv ℝ (sphericalRhs d f u) x (mu R x) := by
  have hm := mem_disk.mpr hx.le
  have ha := null_act (a := x) (h.psd hm) (by rw [form_Hess (h.reg.c3.c2 _ hm),he])
  have hc : correction x (Hess u x) x = 0 := by simp [correction,ha,symOuter,outer]
  have hw := w_pos x
  have hR := h.radius
  have hp := h.rhs_pos hm
  have hd := h.rhs_conormal hx
  rw [h.derivative hm x,hc,map_zero,neg_zero,zero_sub,sub_neg_eq_add] at hd
  rw [h.conormalMatrix_eq hx he,h.linear_eq hm,h.value_eq hm,map_add,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,lin_self h.degree h.dim.le (h.level _ hm),h.eqn _ hm,
    eq_sub_of_add_eq hd,sphericalRhs]
  field_simp
  ring_nf
  nlinarith only [congrArg (fun z => z * powerRatio d f u x)
    ((w_sq x).trans (by rw [hx]))]

theorem conormal_null_iff (h : RankEquation R k d f u) (hx : ‖x‖ = R) :
    tau (support u) x (mu R x) (mu R x) = 0 ↔ D2 u x x x = 0 := by
  have hw := (w_pos x).ne'
  have hR := h.radius.ne'
  rw [tau_support (h.reg.c3.c2 _ (mem_disk.mpr hx.le)),mu]
  simp [hw,hR]

/-- At a zero conormal radius, F^{μμ} ∇_μ τ_{μμ} = ∇_μ f + f cot θ.
Here R = tan θ and the coefficient acts on μ♭ ⊗ μ♭. -/
theorem conormal_identity (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (hτ : tau (support u) x (mu R x) (mu R x) = 0) :
    normalCoefficient R k u x * tauDerivative (support u) x (mu R x) (mu R x) =
      fderiv ℝ (sphericalRhs d f u) x (mu R x) + R⁻¹ * sphericalRhs d f u x := by
  have hm := mem_disk.mpr hx.le
  have he := (h.conormal_null_iff hx).mp hτ
  have hd := congrArg (linear k u x) (h.conormal_decomposition hx he)
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,h.euler hm,
    h.differentiated_boundary hx he,mul_comm (tauDerivative _ _ _ _)] at hd
  exact hd.symm

theorem radial_derivative_nonneg (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (he : D2 u x x x = 0) : 0 ≤ D3 u x x x x := by
  have hn := h.sphericalRhs_rim hx
  rw [← h.conormal_identity hx ((h.conormal_null_iff hx).mpr he),
    mul_nonneg_iff_of_pos_left (h.normalCoefficient_pos hx),
    h.conormal_radial hx he] at hn
  exact nonneg_of_mul_nonneg_right hn (div_pos (pow_pos (w_pos x) _) (pow_pos h.radius _))

theorem tangent_derivative_nonneg {b : E n} (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (hb : ⟪x,b⟫ = 0) (he : D2 u x b b = 0) : 0 ≤ D3 u x x b b := by
  have hm := mem_disk.mpr hx.le
  have hc := h.reg.c3.c2 _ hm
  have ht := h.conormal_tangent hx hb
  rw [h.conormal_tensor hx (robin_cross h.radius hc h.convex.robin hx hb),
    tau_support hc,tau_support hc,he,mul_zero,add_zero,zero_div,sub_zero] at ht
  apply nonneg_of_mul_nonneg_right _ (div_pos (w_pos x) h.radius)
  rw [ht]
  have hp : 0 ≤ metric x b b := by
    by_cases hz : b = 0
    · simp [hz,metric_eq]
    exact (metric_pos _ hz).le
  exact mul_nonneg (inv_nonneg.mpr h.radius.le)
    (mul_nonneg (div_nonneg (h.convex.nn _ hm _) (w_pos x).le) hp)

/-- Choose a null vector in the conormal or tangential subspace and parallel
transport it along the inward geodesic. -/
theorem parallel_null (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (ha : a ≠ 0) (he : D2 u x a a = 0) :
    ∃ e : ℝ → E n, UnitParallel (Meridian.curve R x) (Meridian.velocity R x) e ∧
      D2 u x (e 0) (e 0) = 0 ∧ 0 ≤ D3 u x x (e 0) (e 0) := by
  have hR := h.radius
  have hg := Meridian.geodesic hR hx
  obtain ⟨b,t,hb,rfl⟩ := split_radial hR hx a
  rw [split_D2 hR h.reg.c3.c2 h.convex.robin hx hb] at he
  have hm := mem_disk.mpr hx.le
  by_cases ht : t = 0
  · subst t
    simp only [zero_smul,add_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at ha he
    have hd := h.tangent_derivative_nonneg hx hb he
    have h₁ : ‖‖b‖⁻¹ • b‖ = 1 := by simp [ha]
    have h₂ : ⟪x,‖b‖⁻¹ • b⟫ = 0 := by rw [real_inner_smul_right,hb,mul_zero]
    refine ⟨_,Meridian.tangent_parallel hR hx h₁ h₂,?_,?_⟩
    · simp [he]
    · have hp := w_pos (Meridian.curve R x 0)
      simp
      positivity
  · have hr : D2 u x x x = 0 := by
      by_contra hn
      have hp := lt_of_le_of_ne (h.convex.nn x hm x) (Ne.symm hn)
      exact (add_pos_of_nonneg_of_pos (h.convex.nn x hm b) (mul_pos (sq_pos_of_ne_zero ht) hp)).ne' he
    have hd := h.radial_derivative_nonneg hx hr
    refine ⟨_,hg.geodesic,?_,?_⟩
    · simp [hg.inward,mu,hr]
    · simp [hg.inward,mu]
      positivity

end RankEquation

end CapillaryLp
