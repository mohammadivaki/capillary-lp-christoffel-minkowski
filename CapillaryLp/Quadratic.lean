import CapillaryLp.GradientImage
import CapillaryLp.DetBounds

/-! # Quadratic perturbations of convex functions -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory

variable {t M : ℝ} {k : ℕ}

def quad (x : E n) := (1/2:ℝ) * ⟪x,x⟫

theorem quad_smooth (n : ℕ) : ContDiff ℝ ∞ (quad (n := n)) := by
  exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_id)

theorem quad_cd2 (x : E n) : ContDiffAt ℝ 2 quad x :=
  ((quad_smooth n).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt

theorem quad_grad (n : ℕ) : gradient (quad (n := n)) = id := by
  funext x
  apply ext_inner_right ℝ
  intro a
  have hd := (hasFDerivAt_id (𝕜 := ℝ) x).inner ℝ (hasFDerivAt_id (𝕜 := ℝ) x)
  rw [inner_gradient_left,show fderiv ℝ quad x = _ from (hd.const_smul (1/2:ℝ)).fderiv]
  simp [fderivInnerCLM,real_inner_comm a x]
  ring

theorem quad_D2 (x a b : E n) : D2 quad x a b = ⟪a,b⟫ := by
  rw [← grad_pair (quad_cd2 x),quad_grad]
  simp

theorem quad_Hess (x : E n) : Hess quad x = 1 := by
  ext i j
  rw [Hess_apply,quad_D2]
  by_cases h : i = j <;> simp [e,Matrix.one_apply,h,Ne.symm]

def pert (t : ℝ) (u : E n → ℝ) := quad + t • u

theorem Strict.pert_strict (hu : Strict R u) (ht : 0 < t) : Strict R (pert t u) where
  reg := fun x hx => (quad_cd2 x).add (contDiffAt_const.smul (hu.reg _ hx))
  pos := by
    intro x hx a ha
    unfold CapillaryLp.pert
    rw [D2_add (quad_cd2 x) (show ContDiffAt ℝ 2 (t • u) x from contDiffAt_const.smul (hu.reg _ hx)),D2_smul (hu.reg _ hx)]
    change 0 < D2 quad x a a + t * D2 u x a a
    rw [quad_D2,real_inner_self_eq_norm_sq]
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos ht (hu.pos _ hx a ha))

theorem pert_Hess (hu : ContDiffAt ℝ 2 u x) (t : ℝ) :
    Hess (pert t u) x = 1 + t • Hess u x := by
  rw [pert,Hess_add (quad_cd2 x) (show ContDiffAt ℝ 2 (t • u) x from contDiffAt_const.smul hu),quad_Hess,Hess_smul hu]

theorem pert_grad (hu : DifferentiableAt ℝ u x) (t : ℝ) :
    gradient (pert t u) x = x + t • gradient u x := by
  have h := point_add (cd2_diff (quad_cd2 x)) (hu.const_smul t)
  rw [point_smul hu] at h
  have he := congrArg Prod.fst h
  change gradient (pert t u) x = gradient quad x + t • gradient u x at he
  rwa [quad_grad] at he

theorem Strict.strong (hu : Strict R u) (ht : 0 < t)
    (hx : x ∈ disk n R) (hy : y ∈ disk n R) :
    pert t u x + ⟪gradient (pert t u) x,y-x⟫ + ‖y-x‖^2 / 2 ≤ pert t u y := by
  rw [pert_grad (hu.reg.diff hx),inner_add_left,real_inner_smul_left,inner_sub_right,
    norm_sub_sq_real,real_inner_comm y x]
  simp only [pert,Pi.add_apply,Pi.smul_apply,smul_eq_mul,quad,real_inner_self_eq_norm_sq]
  linarith only [mul_le_mul_of_nonneg_left (hu.tangent hx hy) ht.le]

def mass (R t : ℝ) (u : E n → ℝ) := ∫ x in disk n R, (1 + t • Hess u x).det

theorem Strict.mass_eq (hu : Strict R u) (t : ℝ) :
    mass R t u = ∫ x in disk n R, (Hess (pert t u) x).det :=
  setIntegral_congr_fun (disk_compact n R).measurableSet
    fun _ hx => by rw [pert_Hess (hu.reg _ hx)]

theorem mass_mono (hR : 0 < R) (ht : 0 < t) (hu : Strict R u) (hv : Strict R v)
    (hle : ∀ x ∈ disk n R, u x ≤ v x)
    (hlt : ∀ x ∈ disk n R, t * (v x - u x) < R^2/8) :
    mass (R/2) t u ≤ mass R t v := by
  have hs := hu.mono (show R/2 ≤ R by linarith)
  rw [hs.mass_eq t,hv.mass_eq t]
  apply (hs.pert_strict ht).volume_mono (hv.pert_strict ht)
  apply image_of_close hR (fun _ hx _ hy => hu.strong ht hx hy) (hv.pert_strict ht).reg
  · intro x hx
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hle x hx) ht.le)
  · intro x hx
    simp only [pert,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linarith only [hlt x hx]

theorem mass_one (hu : Strict R u) (hm : ∀ x ∈ disk n R, ‖gradient u x‖ ≤ M) :
    mass R 1 u ≤ ballVol n (R+M) := by
  rw [hu.mass_eq 1]
  refine (hu.pert_strict zero_lt_one).volume_bound fun x hx => ?_
  rw [pert_grad (hu.reg.diff hx),one_smul]
  exact (norm_add_le _ _).trans (add_le_add (mem_disk.mp hx) (hm _ hx))

theorem mass_cont (hu : C2 R u) (t : ℝ) :
    ContinuousOn (fun x => (1 + t • Hess u x).det) (disk n R) :=
  continuous_id.matrix_det.comp_continuousOn (show ContinuousOn (fun x => (1 : Mat n) + t • Hess u x) (disk n R) from
    (continuousOn_const (c := (1 : Mat n))).add ((continuousOn_const (c := t)).smul hu.Hess_cont))

theorem mass_upper (hu : Strict R u) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (hm : ∀ x ∈ disk n R, ‖gradient u x‖ ≤ M)
    (he : ∀ x ∈ disk n R, md k (t • Hess u x) 1 ≤ 1) :
    mass R t u ≤ t^(k-1) * ballVol n (R+M) + ballVol n R * 2^n := by
  let f (x : E n) := (1 + (1:ℝ) • Hess u x).det
  have hc : ContinuousOn f (disk n R) := mass_cont hu.reg _
  have hi := (hc.integrableOn_compact (μ := volume) (disk_compact n R)).const_mul (t^(k-1))
  have hj := (continuousOn_const (c := (2:ℝ)^n)).integrableOn_compact
    (μ := volume) (disk_compact n R)
  have hl := setIntegral_mono_on ((mass_cont hu.reg t).integrableOn_compact (disk_compact n R))
    (hi.add hj) (disk_compact n R).measurableSet
    (fun x hx => by simpa [f] using det_upper (hu.pd hx) ht hk (he x hx))
  simp only [Pi.add_apply] at hl
  rw [integral_add hi hj,integral_const_mul,setIntegral_const,smul_eq_mul] at hl
  have ht0 := zero_lt_one.trans_le ht
  exact hl.trans (add_le_add (mul_le_mul_of_nonneg_left (mass_one hu hm) (by positivity)) le_rfl)


end CapillaryLp

