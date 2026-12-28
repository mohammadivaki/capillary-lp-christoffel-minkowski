import CapillaryLp.TraceMetric
import CapillaryLp.Round
import CapillaryLp.Rim

/-! # The conormal and the covariant derivative of the tensor of radii -/

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp.TraceEstimate

variable {n : ℕ} {R : ℝ} {u : E n → ℝ} {x a b : E n}

def covTau (s : E n → ℝ) (x v a b : E n) :=
  fderiv ℝ (fun y => tau s y a b) x v -
    tau s x (connection x v a) b - tau s x a (connection x v b)

theorem covTau_chart (hc : ContDiffAt ℝ 3 u x) (v a b : E n) :
    w x * covTau (support u) x v a b = D3 u x v a b +
      (fderiv ℝ w x v * D2 u x a b + fderiv ℝ w x a * D2 u x v b +
        fderiv ℝ w x b * D2 u x a v) / w x := by
  have hw := w_pos x
  have he : (fun y => tau (support u) y a b) =ᶠ[𝓝 x] fun y => D2 u y a b / w y :=
    (hc.eventually (by simp)).mono fun _ hy => tau_support (cd3_to2 hy) a b
  have hh : DifferentiableAt ℝ (fun y => D2 u y a b / w y) x := by
    simp only [div_eq_mul_inv]
    exact (D2_diff_pair hc a b).mul ((w_cd2 x).inv hw.ne' |>.differentiableAt (by simp))
  have hd := (fderiv_line hh v).unique
    ((fderiv_line (D2_diff_pair hc a b) v).div (fderiv_line (w_diff x) v) (by simpa using hw.ne'))
  simp only [zero_smul,add_zero,D_pair hc] at hd
  rw [covTau,he.fderiv_eq,hd,tau_support (cd3_to2 hc),tau_support (cd3_to2 hc)]
  simp [connection]
  field_simp
  ring

theorem covTau_codazzi (hc : ContDiffAt ℝ 3 u x) (v a b : E n) :
    covTau (support u) x v a b = covTau (support u) x a v b := by
  apply mul_left_cancel₀ (w_pos x).ne'
  have he : D2 u x v a = D2 u x a v := (hc.isSymmSndFDerivAt (by norm_num)).eq v a
  rw [covTau_chart hc,covTau_chart hc,D3_left hc v a,he]
  ring

theorem mu_diff (R : ℝ) (x : E n) : DifferentiableAt ℝ (mu R) x := by
  unfold mu
  simp only [div_eq_mul_inv]
  exact ((w_diff x |>.pow 2).mul (differentiableAt_const _)).smul differentiableAt_id

theorem nabla_mu (hR : 0 < R) (ha : ⟪x,a⟫ = 0) :
    fderiv ℝ (mu R) x a + connection x a (mu R x) = R⁻¹ • a := by
  have hw := w_pos x
  have hd := mu_diff R x
  have he := (fderiv_line hd a).unique ((((fderiv_line (w_diff x) a).pow 2).div_const R).smul
    (line_deriv x a 0))
  rw [he,connection,mu]
  simp [D_w,ha,smul_smul]
  rw [← sub_eq_add_neg,← sub_smul]
  congr 1
  field_simp
  nlinarith [w_sq x]

theorem tau_cross (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0) :
    tau (support u) x a (mu R x) = 0 := by
  let s := support u
  let F (z : E n) := fderiv ℝ s z (mu R z) - R⁻¹ * s z
  have he (z : E n) (hz : ‖z‖ = R) : F z = 0 := by
    apply sub_eq_zero.mpr
    apply (mu_iff hR (cd2_diff (support_cd2 (hu.reg z (mem_disk.mpr hz.le))))).mpr
    rw [lift_support]
    exact hu.robin z hz
  have hc : ContDiffAt ℝ 2 s x := support_cd2 (hu.reg _ (mem_disk.mpr hx.le))
  have hd := (hc.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero
  have h₁ := hd.clm_apply (mu_diff R x)
  have h₂ : DifferentiableAt ℝ (fun y => R⁻¹ * s y) x := (differentiableAt_const (R⁻¹)).mul (cd2_diff hc)
  have h := rim_min hR (u:=F) (h₁.sub h₂) hx ha (fun y hy => by rw [he x hx,he y hy])
  unfold F at h
  rw [fderiv_fun_sub h₁ h₂,fderiv_clm_apply hd (mu_diff R x),
    fderiv_fun_mul (differentiableAt_const (R⁻¹)) (cd2_diff hc)] at h
  have hg : metric x a (mu R x) = 0 := by
    rw [metric_eq,mu,map_smul,D2_w,ha,real_inner_comm x a,ha]
    simp
  have hn := congrArg (fderiv ℝ s x) (nabla_mu hR ha)
  simp at h hn
  change tau s x a _ = 0
  rw [tau,covHess,hg]
  unfold D2
  linarith only [hn,h]


theorem radial_cross (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0) :
    D2 u x a x = 0 := by
  have he := tau_cross hR hu hx ha
  have := w_pos x
  rw [tau_support (hu.reg _ (mem_disk.mpr hx.le)),mu,map_smul,smul_eq_mul,
    div_eq_zero_iff,mul_eq_zero] at he
  exact (he.resolve_right (by positivity)).resolve_left (by positivity)

theorem rim_pair (hR : 0 < R) (hu : Cap R u) (hc : ContDiffAt ℝ 3 u x)
    (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0) (hb : ⟪x,b⟫ = 0) :
    D3 u x a b x + D2 u x b a = ⟪a,b⟫ / R^2 * D2 u x x x := by
  let f (z : E n) := D2 u z b z
  let g (z : E n) := D2 u z z z
  let l (z : E n) := ⟪z,b⟫
  let F (z : E n) := R^2 * f z - l z * g z
  have he (z : E n) (hz : ‖z‖ = R) : F z = 0 := by
    have hc : ⟪z,R^2 • b - ⟪z,b⟫ • z⟫ = 0 := by
      rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hz]
      ring
    have h := radial_cross hR hu hz hc
    rw [map_sub,map_smul,map_smul] at h
    exact h
  have hd := (cd3_D2 hc).differentiableAt one_ne_zero
  have hi : DifferentiableAt ℝ (fun z : E n => z) x := differentiableAt_id
  have hf : DifferentiableAt ℝ f x := (hd.clm_apply (differentiableAt_const b)).clm_apply hi
  have hg : DifferentiableAt ℝ g x := (hd.clm_apply hi).clm_apply hi
  have hl : DifferentiableAt ℝ l x := hi.inner ℝ (differentiableAt_const b)
  have hF : DifferentiableAt ℝ F x := ((differentiableAt_const _).mul hf).sub (hl.mul hg)
  have h := rim_min hR hF hx ha (fun y hy => by rw [he x hx,he y hy])
  have hf' : fderiv ℝ f x a = D3 u x a b x + D2 u x b a := by
    unfold f
    rw [fderiv_clm_apply (hd.clm_apply (differentiableAt_const b)) hi,
      fderiv_clm_apply hd (differentiableAt_const b)]
    simp [D3,add_comm]
  have hl' : fderiv ℝ l x a = ⟪a,b⟫ := by
    unfold l
    rw [fderiv_inner_apply ℝ hi (differentiableAt_const b)]
    simp
  unfold F at h
  have hff : DifferentiableAt ℝ (fun z => R^2 * f z) x := (differentiableAt_const _).mul hf
  have hgg : DifferentiableAt ℝ (fun z => l z * g z) x := hl.mul hg
  rw [fderiv_fun_sub hff hgg,fderiv_fun_mul (differentiableAt_const (R^2)) hf,
    fderiv_fun_mul hl hg] at h
  simp [show l x = 0 from hb,hf',hl',g] at h
  field_simp
  linarith only [h]

theorem covTau_mu (hR : 0 < R) (hc : ContDiffAt ℝ 3 u x)
    (ha : ⟪x,a⟫ = 0) (hb : ⟪x,b⟫ = 0) :
    R * w x * covTau (support u) x (mu R x) a b =
      w x ^ 2 * D3 u x a b x + ‖x‖ ^ 2 * D2 u x a b := by
  have hw := w_pos x
  rw [mul_assoc,covTau_codazzi hc,covTau_chart hc,mu]
  simp [D_w,ha,hb,D3_right hc a x b]
  field_simp

/-- The boundary identity for two arbitrary tangent vectors. -/
theorem conormal_identity (hR : 0 < R) (hu : Cap R u) (hc : ContDiffAt ℝ 3 u x)
    (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0) (hb : ⟪x,b⟫ = 0) :
    covTau (support u) x (mu R x) a b =
      R⁻¹ * (tau (support u) x (mu R x) (mu R x) * metric x a b -
        tau (support u) x a b) := by
  have hw := w_pos x
  have hh := rim_pair hR hu hc hx ha hb
  rw [hu.reg.symm (mem_disk.mpr hx.le) b a] at hh
  apply mul_left_cancel₀ (mul_pos hR hw).ne'
  rw [covTau_mu hR hc ha hb,eq_sub_of_add_eq hh,tau_support (cd3_to2 hc),
    tau_support (cd3_to2 hc),metric_eq,D2_w,ha,mu]
  simp
  have hw' := w_sq x
  field_simp
  linear_combination -R^2 * D2 u x a b * hw'

theorem tau_normal (hR : 0 < R) (hu : Cap R u) (hx : ‖x‖ = R)
    {r : ℝ} (he : D2 u x x x = r * D2 w x x x) :
    tau (support u) x (mu R x) (mu R x) = r := by
  have hw := w_pos x
  rw [tau_support (hu.reg _ (mem_disk.mpr hx.le)),mu]
  simp [he,w_radial,hx]
  field_simp

theorem tangential_component (hR : 0 < R) (hu : Cap R u) (hc : ContDiffAt ℝ 3 u x)
    (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0)
    {r : ℝ} (he : D2 u x x x = r * D2 w x x x) :
    D3 u x x a a + D2 u x a a = 1 / w x ^ 2 * r * D2 w x a a := by
  have hw := w_pos x
  have hi := covTau_mu (u:=u) hR hc ha ha
  rw [conormal_identity hR hu hc hx ha ha,tau_normal hR hu hx he,
    tau_support (cd3_to2 hc),metric_eq,D3_right hc a a x,D3_left hc a x] at hi
  field_simp at hi ⊢
  linear_combination -hi + D2 u x a a * w_sq x

end CapillaryLp.TraceEstimate
