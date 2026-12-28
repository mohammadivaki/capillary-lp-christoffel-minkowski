import CapillaryLp.Higher
import CapillaryLp.Minimum

/-! # Tangential differentiation at the rim -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {a : E n}

def rimCurve (R : ℝ) (x a : E n) (t : ℝ) :=
  (R / Real.sqrt (R^2 + t^2 * ‖a‖^2)) • (x + t • a)

theorem rim_mem (hR : 0 < R) (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0) (t : ℝ) :
    ‖rimCurve R x a t‖ = R := by
  have he : ‖x+t • a‖ = Real.sqrt (R^2 + t^2 * ‖a‖^2) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_add_sq_real,hx,real_inner_smul_right,ha,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,Real.sq_sqrt (by positivity)]
    ring
  rw [rimCurve,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),he,div_mul_cancel₀ _ (by positivity)]

theorem rim_zero (hR : 0 < R) (x a : E n) : rimCurve R x a 0 = x := by
  simp [rimCurve,Real.sqrt_sq hR.le,hR.ne']

theorem rim_deriv (hR : 0 < R) (x a : E n) : HasDerivAt (rimCurve R x a) a 0 := by
  have h : HasDerivAt (fun t : ℝ => R^2 + t^2 * ‖a‖^2) 0 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).pow 2).mul_const (‖a‖^2)).const_add (R^2)
  have he := (hasDerivAt_const (0:ℝ) R).div (h.sqrt (by dsimp; positivity)) (by dsimp; positivity)
  have hd := he.smul (line_deriv x a 0)
  simp [Real.sqrt_sq hR.le,hR.ne'] at hd
  exact hd

theorem rim_min (hR : 0 < R) (hu : DifferentiableAt ℝ u x)
    (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0)
    (hm : ∀ y, ‖y‖ = R → u x ≤ u y) : fderiv ℝ u x a = 0 := by
  have hi : IsLocalMin (u ∘ rimCurve R x a) 0 :=
    Eventually.of_forall fun t => by
      simp only [Function.comp_apply,rim_zero hR]
      exact hm _ (rim_mem hR hx ha t)
  have hd : DifferentiableAt ℝ u (rimCurve R x a 0) := by rwa [rim_zero hR]
  simpa only [rim_zero hR] using hi.hasDerivAt_eq_zero
    (hd.hasFDerivAt.comp_hasDerivAt 0 (rim_deriv hR x a))

theorem robin_cross (hR : 0 < R) (hu : ContDiffAt ℝ 2 u x) (hr : Robin R u)
    (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0) : D2 u x a x = 0 := by
  have h := rim_min hR (height_diff hu) hx ha
    (fun y hy => by rw [height_boundary hr hx,height_boundary hr hy])
  rwa [D_height hu,neg_eq_zero] at h

theorem D2_diff_pair (hu : ContDiffAt ℝ 3 u x) (a b : E n) :
    DifferentiableAt ℝ (fun y => D2 u y a b) x :=
  (pairOf a b).differentiableAt.comp x ((cd3_D2 hu).differentiableAt one_ne_zero)

theorem robin_tangent (hR : 0 < R) (hu : ∀ y ∈ disk n R, ContDiffAt ℝ 3 u y)
    (hr : Robin R u) (hx : ‖x‖ = R) (ha : ⟪x,a⟫ = 0) :
    D3 u x x a a = ‖a‖^2 / R^2 * D2 u x x x - D2 u x a a := by
  let f (z : E n) := D2 u z a z
  let g (z : E n) := D2 u z z z
  let l (z : E n) := ⟪z,a⟫
  let F (z : E n) := R^2 * f z - l z * g z
  have he (z : E n) (hz : ‖z‖ = R) : F z = 0 := by
    have hc : ⟪z,R^2 • a - ⟪z,a⟫ • z⟫ = 0 := by
      rw [inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hz]
      ring
    have h := robin_cross hR (cd3_to2 (hu _ (mem_disk.mpr hz.le))) hr hz hc
    rw [map_sub,map_smul,map_smul] at h
    exact h
  have hc := hu x (mem_disk.mpr hx.le)
  have hd := (cd3_D2 hc).differentiableAt one_ne_zero
  have hi : DifferentiableAt ℝ (fun z : E n => z) x := differentiableAt_id
  have hf : DifferentiableAt ℝ f x := (hd.clm_apply (differentiableAt_const a)).clm_apply hi
  have hg : DifferentiableAt ℝ g x := (hd.clm_apply hi).clm_apply hi
  have hl : DifferentiableAt ℝ l x := hi.inner ℝ (differentiableAt_const a)
  have hF : DifferentiableAt ℝ F x := ((differentiableAt_const _).mul hf).sub (hl.mul hg)
  have h := rim_min hR hF hx ha (fun y hy => by rw [he x hx,he y hy])
  have hf' : fderiv ℝ f x a = D3 u x a a x + D2 u x a a := by
    unfold f
    rw [fderiv_clm_apply (hd.clm_apply (differentiableAt_const a)) hi,
      fderiv_clm_apply hd (differentiableAt_const a)]
    simp [D3,add_comm]
  have hl' : fderiv ℝ l x a = ‖a‖^2 := by
    unfold l
    rw [fderiv_inner_apply ℝ hi (differentiableAt_const a)]
    simp
  unfold F at h
  have hff : DifferentiableAt ℝ (fun z => R^2 * f z) x := (differentiableAt_const _).mul hf
  have hgg : DifferentiableAt ℝ (fun z => l z * g z) x := hl.mul hg
  rw [fderiv_fun_sub hff hgg,fderiv_fun_mul (differentiableAt_const (R^2)) hf,
    fderiv_fun_mul hl hg] at h
  simp [show l x = 0 from ha,hf',hl',g] at h
  rw [D3_right hc a a x,D3_left hc a x] at h
  field_simp
  linarith only [h]


end CapillaryLp

