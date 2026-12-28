import CapillaryLp.RankLog
import CapillaryLp.RankBarrier

/-! # The conormal derivative of the support tensor -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp

variable {n k : ℕ} {R d : ℝ} {u f ψ : E n → ℝ} {x a b : E n}

namespace RankEquation

/-- The covariant derivative of τ in the direction a. -/
def covariantTau (s : E n → ℝ) (x a b c : E n) :=
  fderiv ℝ (fun y => tau s y b c) x a -
    tau s x (connection x a b) c - tau s x b (connection x a c)

def tauDerivative (s : E n → ℝ) (x a b : E n) := covariantTau s x a b b

def conormalMatrix (R : ℝ) (s : E n → ℝ) (x : E n) :=
  Matrix.of fun i j => covariantTau s x (mu R x) (e i) (e j)

theorem tau_component (hu : ContDiffAt ℝ 3 u x) (a b c : E n) :
    fderiv ℝ (fun y => tau (support u) y b c) x a =
      (D3 u x a b c * w x - D2 u x b c * fderiv ℝ w x a) / w x ^ 2 := by
  have he : (fun y => tau (support u) y b c) =ᶠ[𝓝 x] fun y => D2 u y b c / w y := by
    filter_upwards [hu.eventually (by simp)] with y hy
    exact tau_support (cd3_to2 hy) b c
  rw [he.fderiv_eq,← D_pair hu]
  have hc : DifferentiableAt ℝ (fun y => D2 u y b c / w y) x := by
    simp only [div_eq_mul_inv]
    exact (D2_diff_pair hu b c).mul ((w_diff x).inv (w_pos x).ne')
  have hd := fderiv_line hc a
  have hg := (fderiv_line (D2_diff_pair hu b c) a).div (fderiv_line (w_diff x) a)
    (by simpa using (w_pos x).ne')
  simp only [zero_smul,add_zero] at hg
  exact hd.unique hg

theorem conormal_mixed {c : E n} (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (hb : D2 u x b x = 0) (hc : D2 u x x c = 0) :
    covariantTau (support u) x (mu R x) b c =
      w x / R * D3 u x x b c + R / w x * D2 u x b c := by
  have hm := mem_disk.mpr hx.le
  have hw := w_pos x
  have hR := h.radius
  rw [covariantTau,tau_component (h.reg.c3 _ hm),tau_support (h.reg.c3.c2 _ hm),
    tau_support (h.reg.c3.c2 _ hm),connection,connection,mu]
  simp [hb,hc,D_w,hx]
  field_simp
  ring

theorem conormal_tensor (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (hb : D2 u x b x = 0) :
    tauDerivative (support u) x (mu R x) b =
      w x / R * D3 u x x b b + R / w x * D2 u x b b :=
  h.conormal_mixed hx hb ((h.reg.c3.c2.symm (mem_disk.mpr hx.le) x b).trans hb)

theorem conormalMatrix_eq (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (he : D2 u x x x = 0) :
    conormalMatrix R (support u) x =
      (w x / R) • fderiv ℝ (Hess u) x x + (R / w x) • Hess u x := by
  have hm := mem_disk.mpr hx.le
  have ha := null_act (a := x) (h.psd hm) (by rw [form_Hess (h.reg.c3.c2 _ hm),he])
  have hz (y : E n) : D2 u x x y = 0 := by
    rw [← form_Hess (h.reg.c3.c2 _ hm),← inner_act,ha,inner_zero_left]
  rw [D_Hess (h.reg.c3 _ hm)]
  ext i j
  exact h.conormal_mixed hx ((h.reg.c3.c2.symm hm _ x).trans (hz _)) (hz _)

/-- The tangential identity from §4, with no unit length restriction. -/
theorem conormal_tangent (h : RankEquation R k d f u) (hx : ‖x‖ = R) (hb : ⟪x,b⟫ = 0) :
    tauDerivative (support u) x (mu R x) b =
      R⁻¹ * (tau (support u) x (mu R x) (mu R x) * metric x b b - tau (support u) x b b) := by
  have hc := h.reg.c3.c2 _ (mem_disk.mpr hx.le)
  have hw := w_pos x
  have hR := h.radius
  rw [h.conormal_tensor hx (robin_cross hR hc h.convex.robin hx hb),
    robin_tangent hR h.reg.c3 h.convex.robin hx hb,tau_support hc,tau_support hc,
    metric_eq,D2_w,hb,real_inner_self_eq_norm_sq,mu]
  simp
  field_simp
  rw [w_sq,hx]
  ring

theorem conormal_radial (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (he : D2 u x x x = 0) :
    tauDerivative (support u) x (mu R x) (mu R x) = w x ^ 5 / R ^ 3 * D3 u x x x x := by
  have hb : D2 u x (mu R x) x = 0 := by simp [mu,he]
  rw [h.conormal_tensor hx hb,mu]
  simp [he]
  ring

/-- The covariant tensor μ♭ ⊗ μ♭. -/
def normalTensor (R : ℝ) (x : E n) :=
  Matrix.of fun i j => metric x (mu R x) (e i) * metric x (mu R x) (e j)

theorem normalTensor_eq (hR : 0 < R) (x : E n) :
    normalTensor R x = (R * w x ^ 2)⁻¹ ^ 2 • outer x x := by
  ext i j
  have he : outer x x i j = ⟪x,e j⟫ * ⟪x,e i⟫ := by
    simpa [form,e,Matrix.mulVec,dotProduct] using outer_form x x (e j) (e i)
  rw [normalTensor,Matrix.of_apply,mu_metric hR,mu_metric hR,Matrix.smul_apply,smul_eq_mul,he]
  ring

theorem normalTensor_form (hR : 0 < R) (x a b : E n) :
    form (normalTensor R x) a b = metric x (mu R x) a * metric x (mu R x) b := by
  rw [normalTensor_eq hR,form_smul,outer_form,mu_metric hR,mu_metric hR]
  ring

def normalCoefficient (R : ℝ) (k : ℕ) (u : E n → ℝ) (x : E n) :=
  linear k u x (normalTensor R x)

theorem normalCoefficient_pos (h : RankEquation R k d f u) (hx : ‖x‖ = R) :
    0 < normalCoefficient R k u x := by
  have hR := h.radius
  have hw := w_pos x
  rw [normalCoefficient,normalTensor_eq hR,map_smul,smul_eq_mul]
  exact mul_pos (by positivity) (h.linear_pos (mem_disk.mpr hx.le)
    (norm_pos_iff.mp (by rwa [hx])))

end RankEquation

end CapillaryLp
