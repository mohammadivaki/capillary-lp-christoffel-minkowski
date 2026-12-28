import CapillaryLp.LLNSphere
import CapillaryLp.RotateLevel

/-! # Orthogonal covariance and small rotations of the sphere -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

open Matrix
variable {Q : E n →L[ℝ] E n} {z : E n}

theorem lap_ortho (hQ : Ortho Q) (hu : ContDiffAt ℝ 2 u (Q x)) :
    lap (u ∘ Q) x = lap u (Q x) := by
  have he : conjugate Q 1 = 1 := form_ext fun a b => by
    rw [form_conjugate,form_one,form_one,hQ _ _]
  rw [conjugate_apply,mul_one] at he
  change (Hess (u ∘ Q) x).trace = (Hess u (Q x)).trace
  rw [Hess_linear Q hu,conjugate_apply,trace_mul_cycle,mul_eq_one_comm.mp he,one_mul]

theorem tangentialLap_ortho (R : ℝ) (hQ : Ortho Q) (hu : ContDiffAt ℝ 2 u (Q x)) :
    tangentialLap R (u ∘ Q) x = tangentialLap R u (Q x) := by
  rw [tangentialLap,tangentialLap,lap_ortho hQ hu,DiskSpace.D2_linear Q hu,
    fderiv_comp _ (cd2_diff hu) Q.differentiableAt,Q.hasFDerivAt.fderiv]
  change lap u (Q x) - D2 u (Q x) (Q (outward R x)) (Q (outward R x)) -
    _ * fderiv ℝ u (Q x) (Q (outward R x)) = _
  simp [outward]

theorem mirror_ortho (x : E n) : Ortho (mirror x) := by
  by_cases hx : x = 0
  · intro a b
    simp [mirror_apply,hx]
  exact mirror_inner hx

theorem mirror_negative (hR : 0 < R) (hx : ‖x‖ = R) :
    mirror (x+x) x = -x := by
  rw [mirror_apply,inner_add_left,real_inner_self_eq_norm_sq,norm_add_sq_real,
    real_inner_self_eq_norm_sq,hx]
  rw [show 2 / (R^2+2*R^2+R^2) * (R^2+R^2) = 1 by field_simp; ring,one_smul]
  abel

theorem mirror_move (hx : ‖x‖ = R) (hz : ‖z‖ = R) : mirror (x+z) (-x) = z := by
  by_cases h : x+z = 0
  · simpa [mirror_apply,h] using (neg_eq_of_add_eq_zero_right h)
  have he : 2 * ⟪x+z,x⟫ = ‖x+z‖^2 := by
    rw [inner_add_left,real_inner_self_eq_norm_sq,norm_add_sq_real,hx,hz,real_inner_comm z x]
    ring
  rw [map_neg,mirror_apply,div_mul_eq_mul_div,he,div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr h)),
    one_smul]
  abel

theorem sphere_rotations (n : ℕ) (hR : 0 < R) :
    ∃ C : ℝ≥0, ∀ x z : E n, ‖x‖ = R → ‖z‖ = R →
      ∃ Q : E n →L[ℝ] E n, Ortho Q ∧ Q x = z ∧ ∀ w, ‖w‖ = R →
        dist (Q w) w ≤ C * dist x z := by
  obtain ⟨K,hK⟩ := compact_lipschitz (annulus_compact n R) (f:=mirror)
    (fun _ hw => mirror_cd (outer_ne hR hw.2))
  refine ⟨max 2 (K * R.toNNReal),fun x z hx hz => ?_⟩
  let Q := mirror (x+z) ∘L mirror (x+x)
  have hQ : Ortho Q := (mirror_ortho _).comp (mirror_ortho _)
  have hi : x+x ≠ 0 := by
    rw [← norm_pos_iff,← two_smul ℝ x,norm_smul,hx,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    positivity
  refine ⟨Q,hQ,?_,fun w hw => ?_⟩
  · rw [ContinuousLinearMap.comp_apply,mirror_negative hR hx]
    exact mirror_move hx hz
  rw [NNReal.coe_max,NNReal.coe_mul,Real.coe_toNNReal _ hR.le,NNReal.coe_ofNat]
  by_cases h : R ≤ dist x z
  · apply (dist_le_norm_add_norm _ _).trans
    rw [hQ.norm,hw]
    exact (by linarith : R+R ≤ 2*dist x z).trans (by gcongr; exact le_max_left _ _)
  have hxx : ‖x+x‖ = 2*R := by simp [← two_smul ℝ x,norm_smul,hx]
  have h₁ : x+x ∈ annulus n R := ⟨mem_disk.mpr hxx.le,hxx.ge.trans' (by linarith)⟩
  have hd : dist (x+z) (x+x) = dist x z := by rw [dist_add_left,dist_comm]
  have h₂ : x+z ∈ annulus n R := by
    refine ⟨mem_disk.mpr ((norm_add_le _ _).trans (by linarith)),?_⟩
    change R ≤ ‖x+z‖
    have hh := abs_le.mp (abs_norm_sub_norm_le (x+z) (x+x))
    rw [← dist_eq_norm,hd,hxx] at hh
    linarith
  let a := mirror (x+x) w
  have he : dist (Q w) w = ‖(mirror (x+z) - mirror (x+x)) a‖ := by
    simp [Q,a,dist_eq_norm,mirror_inv hi]
  rw [he]
  refine ((mirror (x+z) - mirror (x+x)).le_opNorm a).trans ?_
  rw [← dist_eq_norm,show ‖a‖ = R from (mirror_norm hi w).trans hw]
  have hl := hK.dist_le_mul _ h₂ _ h₁
  rw [hd] at hl
  exact (mul_le_mul_of_nonneg_right hl hR.le).trans (by
    rw [mul_right_comm]; gcongr; exact le_max_right _ _)

end CapillaryLp.DiskSpace.LLN
