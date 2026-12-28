import CapillaryLp.RankBoundary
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
  obtain ⟨B⟩ := h.adapted_frame hx
  have he := h.euler_sum hx B
  rw [Fintype.sum_option,show B.dir R none = mu R x from rfl,hτ,mul_zero,zero_add] at he
  rw [h.conormal_sum hx B]
  simp_rw [hτ,sub_zero]
  rw [← Finset.sum_mul,he,mul_comm _ R⁻¹]

theorem conormal_quotient (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (hτ : tau (support u) x (mu R x) (mu R x) = 0) :
    tauDerivative (support u) x (mu R x) (mu R x) =
      (fderiv ℝ (sphericalRhs d f u) x (mu R x) + R⁻¹ * sphericalRhs d f u x) /
        normalCoefficient R k u x := by
  rw [eq_div_iff (h.normalCoefficient_pos hx).ne',mul_comm,h.conormal_identity hx hτ]

theorem radial_derivative_nonneg (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (hb : -R⁻¹ ≤ fderiv ℝ (fun y => Real.log (sphericalRhs d f u y)) x (mu R x))
    (he : D2 u x x x = 0) : 0 ≤ D3 u x x x x := by
  have hn := div_nonneg (h.sphericalRhs_rim hx hb) (h.normalCoefficient_pos hx).le
  rw [← h.conormal_quotient hx ((h.conormal_null_iff hx).mpr he),h.conormal_radial hx he] at hn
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
    (hlog : -R⁻¹ ≤ fderiv ℝ (fun y => Real.log (sphericalRhs d f u y)) x (mu R x))
    (ha : a ≠ 0) (he : D2 u x a a = 0) :
    ∃ e : ℝ → E n, UnitParallel (Meridian.curve R x) (Meridian.velocity R x) e ∧
      D2 u x (e 0) (e 0) = 0 ∧ 0 ≤ D3 u x x (e 0) (e 0) := by
  have hR := h.radius
  have hg := Meridian.geodesic hR hx
  obtain ⟨B⟩ := h.adapted_frame hx
  obtain ⟨i,hi⟩ := B.null_direction h hx ha he
  cases i with
  | some i =>
    have hb : ⟪x,B.dir R (some i)⟫ = 0 := by
      rw [RimFrame.dir,real_inner_smul_right,B.tangent,mul_zero]
    have hd := h.tangent_derivative_nonneg hx hb hi
    have hu : ‖(B.basis i : E n)‖ = 1 := B.basis.norm_eq_one i
    refine ⟨_,Meridian.tangent_parallel hR hx hu (B.tangent i),?_,?_⟩
    · rw [hg.start]
      exact hi
    · rw [hg.start]
      exact hd
  | none =>
    have hr := (h.conormal_null_iff hx).mp (by
      rw [tau_support (h.reg.c3.c2 _ (mem_disk.mpr hx.le))]
      exact (congrArg (· / w x) hi).trans (zero_div _))
    have hd := h.radial_derivative_nonneg hx hlog hr
    refine ⟨_,hg.geodesic,?_,?_⟩
    · simp [hg.inward,mu,hr]
    · simp [hg.inward,mu]
      positivity

end RankEquation

end CapillaryLp
