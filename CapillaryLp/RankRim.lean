import CapillaryLp.RankDifferential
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

/-- The differentiated equation and Euler's identity in affine coordinates. -/
theorem radial_derivative_nonneg (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (he : D2 u x x x = 0) : 0 ≤ D3 u x x x x := by
  have hm := mem_disk.mpr hx.le
  have ha := null_act (a := x) (h.psd hm) (by rw [form_Hess (h.reg.c3.c2 _ hm),he])
  have hc : correction x (Hess u x) x = 0 := by simp [correction,ha,symOuter,outer]
  have hi := congrArg (lin k x (Hess u x)) (h.radial_identity hx he)
  rw [map_add,lin_self h.degree h.dim.le (h.level _ hm),h.eqn _ hm,map_smul,smul_eq_mul] at hi
  have hd := h.derivative hm x
  rw [hc,map_zero,neg_zero,zero_sub] at hd
  have hR := h.radius
  have hL := h.elliptic hm (a := x) (norm_pos_iff.mp (by rwa [hx]))
  have hn := sub_nonneg.mpr (h.rhs_rim hx)
  rw [hd,sub_neg_eq_add,add_comm,hi,mul_nonneg_iff_of_pos_right hL] at hn
  rwa [le_div_iff₀ (by positivity : 0 < R^4),zero_mul] at hn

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
    have hd : 0 ≤ D3 u x x b b := by
      rw [robin_tangent hR h.reg.c3 h.convex.robin hx hb,he,sub_zero]
      exact mul_nonneg (by positivity) (h.convex.nn _ hm _)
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
