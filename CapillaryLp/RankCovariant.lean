import CapillaryLp.RankSphere

/-! # The viscosity inequality with the spherical metric -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp

variable {n k : ℕ} {R d : ℝ} {u f ψ : E n → ℝ} {x a b : E n}

namespace RankEquation

theorem norm_le_rootNorm (x z : E n) : ‖z‖ ≤ rootNorm x z := by
  apply Real.le_sqrt_of_sq_le
  rw [w_sq]
  exact (le_add_of_nonneg_right (sq_nonneg ⟪x,z⟫)).trans
    (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (sq_nonneg ‖x‖)))

theorem rootNorm_scale (x z : E n) (t : ℝ) :
    rootNorm x (t • z) = |t| * rootNorm x z := by
  unfold rootNorm
  rw [norm_smul,Real.norm_eq_abs,real_inner_smul_right,mul_pow,mul_pow,sq_abs,
    ← mul_add,mul_left_comm,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]

theorem value_cont (h : RankEquation R k d f u) :
    ContinuousOn (value k u) (disk n R) := by
  have hh : ContinuousOn (powerRatio d f u) (disk n R) :=
    fun _ hy => (h.rhs_cd hy).continuousAt.continuousWithinAt
  exact ((w_smooth.continuous.continuousOn).div hh
    (fun _ hx => (h.rhs_pos hx).ne')).congr fun _ hx => h.value_eq hx

theorem linear_cont (h : RankEquation R k d f u) :
    ContinuousOn (linear k u) (disk n R) := by
  have hh : ContinuousOn (fun x => lin k x (Hess u x)) (disk n R) :=
    fun _ hy => (h.lin_cont hy).continuousWithinAt
  refine ((h.value_cont.pow 2).smul hh).congr fun _ hx => ?_
  exact ContinuousLinearMap.ext (h.linear_eq hx)

set_option maxHeartbeats 550000 in
theorem connection_bound (h : RankEquation R k d f u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ disk n R, ∀ z : E n,
      lin k x (Hess u x) (symOuter (drift x) z) ≤ B * ‖z‖ := by
  let S := disk n R ×ˢ sphere (0:E n) 1
  let G (p : E n × E n) := lin k p.1 (Hess u p.1) (symOuter (drift p.1) p.2)
  have hc : ContinuousOn G S := by
    intro p hp
    exact (((h.lin_cont hp.1).comp continuousAt_fst).clm_apply
      (cont_symOuter ((drift_cd _).continuousAt.comp continuousAt_fst)
        continuousAt_snd)).continuousWithinAt
  obtain ⟨B,hB⟩ := ((disk_compact n R).prod (isCompact_sphere _ _)).bddAbove_image hc
  refine ⟨max B 0,le_max_right _ _,fun x hx z => ?_⟩
  by_cases hz : z = 0
  · subst z
    rw [show symOuter (drift x) 0 = 0 from map_zero (symTensor n (drift x)),map_zero,norm_zero,mul_zero]
  have hp := norm_pos_iff.mpr hz
  have he : G (x,‖z‖⁻¹ • z) ≤ B :=
    hB ⟨(x,‖z‖⁻¹ • z),⟨hx,mem_sphere_zero_iff_norm.mpr (by simp [hz])⟩,rfl⟩
  unfold G at he
  simp only [symOuter_smul_right,map_smul,smul_eq_mul,← div_eq_inv_mul] at he
  exact (div_le_iff₀ hp).mp (he.trans (le_max_left _ _))

def gradientLength (ψ : E n → ℝ) (x : E n) :=
  Real.sqrt (metric x (sphericalGradient ψ x) (sphericalGradient ψ x))

/-- Lower tests for λ₁ on the interior of the cap. -/
def SphericalViscosity (R : ℝ) (k : ℕ) (u : E n → ℝ) (C : ℝ) :=
  ∀ x : E n, ‖x‖ < R → ∀ ψ, ContDiffAt ℝ 2 ψ x → ψ x = leastRadius u x →
    (∀ᶠ y in 𝓝 x, ψ y ≤ leastRadius u y) →
    linear k u x (sphericalHessian ψ x) ≤ C * (ψ x + gradientLength ψ x)

theorem spherical_viscosity (h : RankEquation R k d f u) :
    ∃ C : ℝ, 0 ≤ C ∧ SphericalViscosity R k u C := by
  obtain ⟨C,hC,hv⟩ := h.viscosity_inequality
  obtain ⟨B,hB,hb⟩ := h.connection_bound
  obtain ⟨A,hA⟩ := (disk_compact n R).bddAbove_image (h.value_cont.pow 2)
  refine ⟨max A 0 * (C+B),mul_nonneg (le_max_right _ _) (add_nonneg hC hB),
    fun x hx ψ hc he ht => ?_⟩
  have hm := mem_disk.mpr hx.le
  have ha : value k u x ^ 2 ≤ A := hA ⟨x,hm,rfl⟩
  have hp : 0 ≤ ψ x := by
    rw [he,h.leastRadius_lower hm]
    simpa only [zero_mul] using h.convex.nn x hm
  have hg : ‖gradient ψ x‖ ≤ gradientLength ψ x := by
    rw [gradientLength,gradient_norm]
    exact norm_le_rootNorm _ _
  rw [h.linear_eq hm,sphericalHessian_eq,map_add,mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg (value k u x)))
    (mul_le_mul_of_nonneg_right (ha.trans (le_max_left _ _))
      (mul_nonneg (add_nonneg hC hB) (add_nonneg hp ((norm_nonneg _).trans hg))))
  rw [add_mul]
  exact add_le_add ((hv x hx ψ hc he ht).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hg _) hC)) ((hb _ hm _).trans (mul_le_mul_of_nonneg_left
    (hg.trans (le_add_of_nonneg_left hp)) hB))

end RankEquation

end CapillaryLp
