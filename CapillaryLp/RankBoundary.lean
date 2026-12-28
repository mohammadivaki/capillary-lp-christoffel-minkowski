import CapillaryLp.RankContraction

/-! # The conormal derivative of the equation in the adapted frame -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u f : E n → ℝ} {x a : E n} {k : ℕ} {d : ℝ}

open Matrix
open scoped Matrix.Norms.Elementwise

namespace RankEquation

/-- The contraction of F^{ij} with τ by homogeneity. -/
theorem euler (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    linear k u x (tauMat (support u) x) = sphericalRhs d f u x := by
  have hw := w_pos x
  have hp := h.rhs_pos hx
  rw [h.linear_eq hx,h.value_eq hx,tauMat_eq (support_cd2 (h.reg.c3.c2 _ hx)),
    lift_support,map_smul,smul_eq_mul,lin_self h.degree h.dim.le (h.level _ hx),
    h.eqn _ hx,sphericalRhs]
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

/-- The covariant derivative in the chart, including the connection terms
in the mixed and normal entries. -/
theorem conormal_form (h : RankEquation R k d f u) (hx : ‖x‖ = R) (a b : E n) :
    covariantTau (support u) x (mu R x) a b =
      form ((w x / R) • (fderiv ℝ (Hess u) x x + correction x (Hess u x) x) +
        (R / w x) • Hess u x) a b := by
  have hm := mem_disk.mpr hx.le
  have hc := h.reg.c3 _ hm
  have hw := w_pos x
  have hR := h.radius
  rw [covariantTau,tau_component hc,tau_support (cd3_to2 hc),tau_support (cd3_to2 hc),
    form_add,form_smul,form_smul,form_add,form_D_Hess hc,correction,symOuter_form,
    inner_act,inner_act,form_Hess (cd3_to2 hc),form_Hess (cd3_to2 hc),form_Hess (cd3_to2 hc),
    connection,connection,mu,drift]
  simp [D_w,hx,h.reg.c3.c2.symm hm a x,real_inner_smul_left]
  field_simp
  ring

private theorem conormal_chart_symm (h : RankEquation R k d f u) (hx : ‖x‖ = R) :
    ((w x / R) • (fderiv ℝ (Hess u) x x + correction x (Hess u x) x) +
      (R / w x) • Hess u x).IsHermitian := by
  have hm := mem_disk.mpr hx.le
  exact (((D_Hess_symm (h.reg.c3 _ hm) x).add (symOuter_symm _ _)).smul
    (by exact star_trivial _)).add ((h.psd hm).isHermitian.smul (by exact star_trivial _))

theorem conormal_matrix (h : RankEquation R k d f u) (hx : ‖x‖ = R) :
    conormalMatrix R (support u) x = (w x / R) •
      (fderiv ℝ (Hess u) x x + correction x (Hess u x) x) + (R / w x) • Hess u x := by
  ext i j
  rw [conormalMatrix,Matrix.of_apply,h.conormal_form hx]
  rw [form_symm (h.conormal_chart_symm hx)]
  simp [form,e,Matrix.mulVec,dotProduct]

theorem conormal_symm (h : RankEquation R k d f u) (hx : ‖x‖ = R) :
    (conormalMatrix R (support u) x).IsHermitian := by
  rw [h.conormal_matrix hx]
  exact h.conormal_chart_symm hx

/-- Differentiate F(τ) = f in the conormal direction at an arbitrary boundary point. -/
theorem differentiated_boundary (h : RankEquation R k d f u) (hx : ‖x‖ = R) :
    linear k u x (conormalMatrix R (support u) x) =
      fderiv ℝ (sphericalRhs d f u) x (mu R x) := by
  have hm := mem_disk.mpr hx.le
  have hw := w_pos x
  have hR := h.radius
  have hp := h.rhs_pos hm
  have hd := h.rhs_conormal hx
  rw [h.derivative hm x] at hd
  rw [h.conormal_matrix hx,h.linear_eq hm,h.value_eq hm,map_add,map_smul,map_smul,
    map_add,smul_eq_mul,smul_eq_mul,lin_self h.degree h.dim.le (h.level _ hm),h.eqn _ hm,
    eq_sub_of_add_eq hd,sphericalRhs]
  field_simp
  ring_nf
  nlinarith only [congrArg (fun z => z * powerRatio d f u x)
    ((w_sq x).trans (by rw [hx]))]

theorem differentiated_sum (h : RankEquation R k d f u) (hx : ‖x‖ = R) (B : RimFrame u x) :
    ∑ i, B.coeff R k i * tauDerivative (support u) x (mu R x) (B.dir R i) =
      fderiv ℝ (sphericalRhs d f u) x (mu R x) := by
  rw [← h.differentiated_boundary hx,B.contraction h hx (h.conormal_symm hx)]
  simp_rw [tauDerivative,h.conormal_form hx,h.conormal_matrix hx]

/-- At every boundary point,
F^{μμ} ∇_μ τ_{μμ} = ∇_μ f + ∑_α F^{αα} (τ_{αα} − τ_{μμ}) cot θ. -/
theorem conormal_sum (h : RankEquation R k d f u) (hx : ‖x‖ = R) (B : RimFrame u x) :
    normalCoefficient R k u x * tauDerivative (support u) x (mu R x) (mu R x) =
      fderiv ℝ (sphericalRhs d f u) x (mu R x) +
        ∑ i, B.coeff R k (some i) *
          (tau (support u) x (B.dir R (some i)) (B.dir R (some i)) -
            tau (support u) x (mu R x) (mu R x)) * R⁻¹ := by
  have hd := h.differentiated_sum hx B
  rw [Fintype.sum_option,B.coeff_normal h.radius] at hd
  rw [← hd,add_assoc,← Finset.sum_add_distrib]
  suffices hs : ∀ i, B.coeff R k (some i) *
      tauDerivative (support u) x (mu R x) (B.dir R (some i)) +
      B.coeff R k (some i) * (tau (support u) x (B.dir R (some i)) (B.dir R (some i)) -
        tau (support u) x (mu R x) (mu R x)) * R⁻¹ = 0 by
    simp only [hs,Finset.sum_const_zero,add_zero]
    rfl
  intro i
  have ht : ⟪x,B.dir R (some i)⟫ = 0 := by
    rw [RimFrame.dir,real_inner_smul_right,B.tangent,mul_zero]
  rw [h.conormal_tangent hx ht,B.unit h.radius hx]
  ring

theorem euler_sum (h : RankEquation R k d f u) (hx : ‖x‖ = R) (B : RimFrame u x) :
    ∑ i, B.coeff R k i * tau (support u) x (B.dir R i) (B.dir R i) =
      sphericalRhs d f u x := by
  have hm := mem_disk.mpr hx.le
  have hc := h.reg.c3.c2 _ hm
  rw [← h.euler hm,B.contraction h hx (tauMat_symm (support_cd2 hc))]
  simp_rw [tauMat_eq (support_cd2 hc),lift_support,form_smul,form_Hess hc,tau_support hc,
    inv_mul_eq_div]

end RankEquation

end CapillaryLp
