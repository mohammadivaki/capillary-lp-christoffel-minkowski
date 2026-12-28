import CapillaryLp.Problem
import CapillaryLp.Minimum
import CapillaryLp.PrescribedBounds

/-! # The quotient by the model support, Proposition 3.2 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {s f : E n → ℝ} {k : ℕ} {p : ℝ} {φ : E n → ℝ}

def ell (R : ℝ) (x : E n) := support (model R) x

def ratio (R : ℝ) (u : E n → ℝ) (x : E n) := support u x / ell R x

theorem ell_pos (hR : 0 < R) (x : E n) : 0 < ell R x :=
  div_pos (model_pos hR x) (w_pos x)

theorem ell_cd2 (R : ℝ) (x : E n) : ContDiffAt ℝ 2 (ell R) x :=
  support_cd2 ((model_smooth _).contDiffAt.of_le (by simp))

theorem ratio_cd2 (hR : 0 < R) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 2 (ratio R u) x :=
  (support_cd2 hu).div (ell_cd2 R x) (ell_pos hR x).ne'

theorem ratio_eq (R : ℝ) (u : E n → ℝ) (x : E n) : ratio R u x = u x / model R x := by
  rw [ratio,ell,support,support,div_div_div_cancel_right₀ (w_pos x).ne']

theorem ratio_mul (hR : 0 < R) (u : E n → ℝ) :
    (fun x => ratio R u x * ell R x) = support u :=
  funext fun x => div_mul_cancel₀ _ (ell_pos hR x).ne'

theorem tau_ell (R : ℝ) (x a b : E n) : tau (ell R) x a b = metric x a b := by
  unfold ell
  rw [tau_support ((model_smooth _).contDiffAt.of_le (by simp)),D2_model,metric_eq]

theorem tau_mul (hs : ContDiffAt ℝ 2 s x) (hf : ContDiffAt ℝ 2 f x) (a b : E n) :
    tau (fun y => s y * f y) x a b = f x * covHess s x a b +
      fderiv ℝ s x a * fderiv ℝ f x b + fderiv ℝ s x b * fderiv ℝ f x a +
      s x * tau f x a b := by
  unfold tau covHess
  rw [D2_mul hs hf,fderiv_fun_mul (cd2_diff hs) (cd2_diff hf)]
  simp
  ring

def ratioTensor (R : ℝ) (g : E n → ℝ) (x a b : E n) :=
  ell R x * covHess g x a b + fderiv ℝ g x a * fderiv ℝ (ell R) x b +
    fderiv ℝ g x b * fderiv ℝ (ell R) x a + g x * metric x a b

def ratioMat (R : ℝ) (g : E n → ℝ) (x : E n) : Mat n :=
  Matrix.of fun i j => ratioTensor R g x (e i) (e j)

theorem ratio_matrix (hR : 0 < R) (hu : ContDiffAt ℝ 2 u x) :
    ratioMat R (ratio R u) x = tauMat (support u) x := by
  ext i j
  have he := tau_mul (ratio_cd2 hR hu) (ell_cd2 R x) (e i) (e j)
  rw [ratio_mul hR,tau_ell] at he
  exact he.symm

theorem support_robin (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = R) :
    fderiv ℝ (support u) x (mu R x) = R⁻¹ * support u x := by
  rw [mu_iff hR (cd2_diff (support_cd2 (hu.reg _ (mem_disk.mpr hx.le)))),lift_support]
  exact hu.robin _ hx

theorem ratio_neumann (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = R) :
    fderiv ℝ (ratio R u) x (mu R x) = 0 := by
  have he := support_robin hR hu hx
  have hf : fderiv ℝ (ell R) x (mu R x) = R⁻¹ * ell R x :=
    support_robin hR (model_cap n R) hx
  have hi := congrArg (fun f => fderiv ℝ f x (mu R x)) (ratio_mul hR u)
  rw [fderiv_fun_mul (cd2_diff (ratio_cd2 hR (hu.reg _ (mem_disk.mpr hx.le))))
    (cd2_diff (ell_cd2 R x)),he] at hi
  simp at hi
  rw [hf] at hi
  have hj := congrFun (ratio_mul hR u) x
  apply (mul_eq_zero.mp (show ell R x * fderiv ℝ (ratio R u) x (mu R x) = 0 by
    linarith only [hi,congrArg (R⁻¹ * ·) hj])).resolve_left (ell_pos hR x).ne'

theorem proposition_3_2 (hu : Solves R k p φ u) (hR : 0 < R) (hk : k ≤ n) :
    (∀ x ∈ disk n R, ∃ hs : (ratioMat R (ratio R u) x).IsHermitian,
      Matrix.eigenEsymm (raised (gMat x) (ratioMat R (ratio R u) x)) (raised_symm _ hs) k =
        (ratio R u x * ell R x) ^ (p-1) * φ x) ∧
    (∀ x, ‖x‖ = R → fderiv ℝ (ratio R u) x (mu R x) = 0) := by
  refine ⟨fun x hx => ?_,fun _ hx => ratio_neumann hR hu.cap hx⟩
  rw [ratio_matrix hR (hu.cap.reg _ hx),show ratio R u x * ell R x = support u x from
    congrFun (ratio_mul hR u) x]
  exact ⟨tauMat_symm (support_cd2 (hu.cap.reg _ hx)),
    (sigma_eigen (hu.cap.reg _ hx) hk).trans (hu.eqn x hx)⟩


end CapillaryLp

