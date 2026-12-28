import CapillaryLp.Angle
import CapillaryLp.Metric
import CapillaryLp.Equation
import CapillaryLp.Spectrum

/-! # The spherical Hessian, its eigenvalues and the Robin condition -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {s : E n → ℝ} {k : ℕ}

def covHess (s : E n → ℝ) (x a b : E n) :=
  D2 s x a b - fderiv ℝ s x (connection x a b)

def tau (s : E n → ℝ) (x a b : E n) := covHess s x a b + s x * metric x a b

def gMat (x : E n) : Mat n := Matrix.of fun i j => metric x (e i) (e j)
def tauMat (s : E n → ℝ) (x : E n) : Mat n := Matrix.of fun i j => tau s x (e i) (e j)

theorem tau_eq (hs : ContDiffAt ℝ 2 s x) (a b : E n) :
    tau s x a b = D2 (lift s) x a b / w x := by
  unfold lift
  rw [tau,covHess,connection,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    metric_eq,D2_mul (w_cd2 x) hs]
  have hw := w_pos x
  field_simp
  ring

theorem support_cd2 (hu : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 2 (support u) x :=
  hu.div (w_cd2 x) (w_pos x).ne'

theorem tau_support (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    tau (support u) x a b = D2 u x a b / w x := by
  rw [tau_eq (support_cd2 hu),lift_support]

theorem gMat_eq (x : E n) : gMat x = (w x)⁻¹ • Hess w x := by
  ext i j
  simp [gMat,metric_eq,div_eq_inv_mul]

theorem tauMat_eq (hs : ContDiffAt ℝ 2 s x) : tauMat s x = (w x)⁻¹ • Hess (lift s) x := by
  ext i j
  simp [tauMat,tau_eq hs,div_eq_inv_mul]

theorem gMat_pos (x : E n) : (gMat x).PosDef := by
  rw [gMat_eq]
  exact (Hess_w_pos x).smul (inv_pos.mpr (w_pos x))

theorem tauMat_symm (hs : ContDiffAt ℝ 2 s x) : (tauMat s x).IsHermitian := by
  rw [tauMat_eq hs]
  exact Matrix.IsHermitian.smul (Matrix.isHermitian_hessianMatrix ((w_cd2 x).mul hs)) (by simp [IsSelfAdjoint])

theorem tauMat_pos (hu : Cap R u) (hx : x ∈ disk n R) : (tauMat (support u) x).PosDef := by
  rw [tauMat_eq (support_cd2 (hu.reg _ hx)),lift_support]
  exact (hu.Hess_posDef hx).smul (inv_pos.mpr (w_pos x))

/-- The eigenvalue expression for the left side of the equation. -/
theorem sigma_eigen (hu : ContDiffAt ℝ 2 u x) (hk : k ≤ n) :
    Matrix.eigenEsymm (raised (gMat x) (tauMat (support u) x))
      (raised_symm _ (tauMat_symm (support_cd2 hu))) k = sigma k u x := by
  rw [raised_esymm (gMat_pos x) (tauMat_symm (support_cd2 hu)) hk,gMat_eq,tauMat_eq (support_cd2 hu),lift_support,
    md_smul k hk,md_smul_right hk,Matrix.det_smul,Fintype.card_fin,
    ← mul_assoc ((w x)⁻¹ ^ k),← pow_add,Nat.add_sub_of_le hk]
  unfold sigma area mixedHess
  have hw := w_pos x
  field_simp

theorem curvature_eigen (hu : Cap R u) (hx : x ∈ disk n R) (hk : k ≤ n) :
    Matrix.eigenEsymm (raised (Hess u x) (Hess w x))
      (raised_symm _ (Hess_w_pos x).isHermitian) k = curvature k u x :=
  raised_esymm (hu.Hess_posDef hx) (Hess_w_pos x).isHermitian hk

/-- Coordinate vector of the outward unit conormal at the rim. -/
def mu (R : ℝ) (x : E n) := (w x ^ 2 / R) • x

theorem mu_metric (hR : 0 < R) (x a : E n) :
    metric x (mu R x) a = ⟪x,a⟫ / (R * w x ^ 2) := by
  rw [metric_eq,D2_w,mu,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hw := w_pos x
  field_simp
  rw [w_sq]
  ring

theorem mu_unit (hR : 0 < R) (hx : ‖x‖ = R) : metric x (mu R x) (mu R x) = 1 := by
  rw [mu_metric hR,mu,real_inner_smul_right,real_inner_self_eq_norm_sq,hx]
  have hw := w_pos x
  field_simp

theorem mu_normal (hR : 0 < R) (ha : ⟪x,y⟫ = 0) : metric x (mu R x) y = 0 := by
  rw [mu_metric hR,ha,zero_div]

theorem mu_outward (hR : 0 < R) (hx : ‖x‖ = R) : 0 < ⟪x,mu R x⟫ := by
  rw [mu,real_inner_smul_right,real_inner_self_eq_norm_sq,hx]
  have hw := w_pos x
  positivity

theorem mu_height (hR : 0 < R) (hs : DifferentiableAt ℝ s x) :
    w x * height (lift s) x = s x - R * fderiv ℝ s x (mu R x) := by
  unfold height lift
  rw [fderiv_fun_mul (w_diff x) hs,mu,map_smul,smul_eq_mul]
  simp [D_w]
  have hw := w_pos x
  field_simp
  nlinarith only [congrArg (· * s x) (w_sq x)]

theorem mu_iff (hR : 0 < R) (hs : DifferentiableAt ℝ s x) :
    fderiv ℝ s x (mu R x) = R⁻¹ * s x ↔ fderiv ℝ (lift s) x x = lift s x := by
  rw [← div_eq_inv_mul,eq_div_iff hR.ne',mul_comm,← sub_eq_zero,← neg_eq_zero,
    neg_sub,← mu_height hR hs,mul_eq_zero,or_iff_right (w_pos x).ne',height,sub_eq_zero,eq_comm]

theorem mu_le_iff (hR : 0 < R) (hs : DifferentiableAt ℝ s x) :
    fderiv ℝ s x (mu R x) ≤ R⁻¹ * s x ↔ 0 ≤ height (lift s) x := by
  rw [← div_eq_inv_mul,le_div_iff₀ hR,mul_comm,← sub_nonneg,← mu_height hR hs,
    mul_nonneg_iff_of_pos_left (w_pos x)]

theorem robin_angle {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < Real.pi / 2)
    (hu : Cap (Real.tan θ) u) (hx : ‖x‖ = Real.tan θ) :
    fderiv ℝ (support u) x (mu (Real.tan θ) x) = Real.cot θ * support u x := by
  have hR := Real.tan_pos_of_pos_of_lt_pi_div_two hθ hθ'
  have he : Real.cot θ = (Real.tan θ)⁻¹ := by
    rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]
  rw [he,mu_iff hR (cd2_diff (support_cd2 (hu.reg _ (mem_disk.mpr hx.le)))),lift_support]
  exact hu.robin _ hx


end CapillaryLp

