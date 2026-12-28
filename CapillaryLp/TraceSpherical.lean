import CapillaryLp.TraceProduct
import CapillaryLp.Round

/-! # The spherical Laplacian in the proof of Lemma 4.1 -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n k : ℕ} {u f g : E n → ℝ} {x : E n}

def covMatrix (f : E n → ℝ) (x : E n) : Mat n :=
  Matrix.of fun i j => covHess f x (e i) (e j)

/-- Contraction with the inverse round metric. -/
def laplace (f : E n → ℝ) (x : E n) := tr (gMat x) (covMatrix f x)

def gradPair (f g : E n → ℝ) (x : E n) :=
  tr (gMat x) (symOuter (gradient f x) (gradient g x)) / 2

theorem centered_cd (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 2 (f ∘ recenter x) 0 :=
  (show ContDiffAt ℝ 2 f (recenter x 0) by simpa).comp 0 (recenter_cd0 _)

theorem centered_first (hf : ContDiffAt ℝ 2 f x) :
    fderiv ℝ (f ∘ recenter x) 0 = fderiv ℝ f x := by
  rw [fderiv_comp _ (by simpa using cd2_diff hf) (cd2_diff (recenter_cd0 x)),
    D_recenter_zero,recenter_zero]
  rfl

theorem centered_cov (hf : ContDiffAt ℝ 2 f x) (b d : E n) :
    D2 (f ∘ recenter x) 0 b d = covHess f x b d := by
  have hh := D2_mul (factor_cd x 0) (centered_cd hf) b d
  change D2 (pull x f) 0 b d = _ at hh
  rw [D2_pull_zero hf,factor_zero,one_mul,D2_factor,centered_first hf,D_factor,tilt_eq,
    tilt_eq] at hh
  simp at hh
  rw [covHess,connection,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,D_w,D_w,hh]
  ring

theorem centered_matrix (hf : ContDiffAt ℝ 2 f x) :
    covMatrix f x = Hess (f ∘ recenter x) 0 := by
  ext i j
  exact (centered_cov hf _ _).symm

theorem metric_trace (hn : 1 ≤ n) (x : E n) (A : Mat n) :
    tr (gMat x) A = w x * tr (Hess w x) A := by
  rw [gMat_eq,tr_eq hn,tr_eq hn,md_smul_right hn,det_smul,Fintype.card_fin,
    show (w x)⁻¹ ^ n = (w x)⁻¹ ^ (n-1) * (w x)⁻¹ by
      rw [← pow_succ,Nat.sub_add_cancel hn]]
  have := w_pos x
  have := (Hess_w_pos x).det_pos
  field_simp

theorem laplace_support (hn : 1 ≤ n) (hu : ContDiffAt ℝ 2 u x) :
    laplace (support u) x = sigma 1 u x - n * support u x := by
  have he : w x • (covMatrix (support u) x) = Hess u x - support u x • Hess w x := by
    ext i j
    have hh := tau_support hu (e i) (e j)
    rw [tau,metric_eq] at hh
    simp only [covMatrix,of_apply,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Hess_apply]
    have := w_pos x
    field_simp at hh
    linarith only [hh]
  rw [laplace,metric_trace hn,← smul_eq_mul,← map_smul,he,map_sub,map_smul,smul_eq_mul,tr_Hess hn,
    tr_self hn (Hess_w_pos x),mul_comm (support u x)]

theorem laplace_power (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) (hp : 0 < f x)
    (a : ℝ) :
    laplace (fun z => f z ^ a * g z) x =
      a * f x ^ (a-1) * g x * laplace f x +
      a * (a-1) * f x ^ (a-1-1) * gradPair f f x * g x +
      2 * a * f x ^ (a-1) * gradPair f g x + f x ^ a * laplace g x := by
  have hh := centered_cd hf
  have hi := centered_cd hg
  have hp' : 0 < (f ∘ recenter x) 0 := by simpa
  have he := (hf.rpow_const_of_ne hp.ne' (p:=a)).mul hg
  let S := a * f x ^ (a-1) * g x
  let U := a * (a-1) * f x ^ (a-1-1) * g x
  let V := a * f x ^ (a-1)
  have heq : Hess ((fun z => f z ^ a * g z) ∘ recenter x) 0 =
      S • Hess (f ∘ recenter x) 0 + U • outer (gradient f x) (gradient f x) +
      V • symOuter (gradient f x) (gradient g x) + f x ^ a • Hess (g ∘ recenter x) 0 := by
    refine diag_ext (isHermitian_hessianMatrix (centered_cd he))
      ((((isHermitian_hessianMatrix hh).smul (star_trivial _)).add
        ((outer_psd _).isHermitian.smul (star_trivial _))).add
        ((symOuter_symm _ _).smul (star_trivial _)) |>.add
        ((isHermitian_hessianMatrix hi).smul (star_trivial _))) fun b => ?_
    rw [form_Hess (centered_cd he),form_add,form_smul,form_add,form_smul,form_add,form_smul,
      form_smul,form_Hess hh,form_Hess hi,symOuter,form_add,outer_form,outer_form,outer_form,
      inner_gradient_left,inner_gradient_left]
    change D2 (fun z => (f ∘ recenter x) z ^ a * (g ∘ recenter x) z) 0 b b = _
    rw [power_product hh hi hp',centered_first hf,centered_first hg]
    simp only [Function.comp_apply,recenter_zero,S,U,V]
    ring
  unfold laplace gradPair
  rw [centered_matrix he,centered_matrix hf,centered_matrix hg,heq]
  simp only [S,U,V,symOuter,map_add,map_smul,smul_eq_mul]
  ring


def rhsRoot (k : ℕ) (q : ℝ) (u g : E n → ℝ) (x : E n) :=
  support u x ^ ((q-1)/k) * g x

set_option maxHeartbeats 600000 in
theorem laplace_expansion (hk : 1 ≤ k) (hkn : k ≤ n) (hu : ContDiffAt ℝ 2 u x)
    (hp : 0 < support u x) (hg : ContDiffAt ℝ 2 g x) (q : ℝ) :
    let a := (q-1)/k
    let s := support u;
    -(k:ℝ) * laplace (rhsRoot k q u g) x =
      (1-q) * s x ^ (a-1) * g x * sigma 1 u x - n * (1-q) * s x ^ a * g x +
      1 / k * (q-1) * (k+1-q) * s x ^ (a-2) * gradPair s s x * g x +
      2 * (1-q) * s x ^ (a-1) * gradPair s g x - k * s x ^ a * laplace g x := by
  let a := (q-1)/k
  let s := support u
  have he : s x ^ (a-1) * s x = s x ^ a := by
    rw [Real.rpow_sub_one hp.ne',div_mul_cancel₀ _ hp.ne']
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  unfold rhsRoot
  dsimp only
  rw [laplace_power (support_cd2 hu) hg hp,laplace_support (hk.trans hkn) hu,
    show (q-1)/k-1-1 = (q-1)/k-2 by ring]
  unfold s a at he
  rw [← he]
  generalize support u x ^ ((q-1)/k-1) = t
  field_simp
  ring

theorem pair_square (f g : E n → ℝ) (x : E n) (r t : ℝ) :
    0 ≤ r^2 * gradPair f f x + 2 * r * t * gradPair f g x + t^2 * gradPair g g x := by
  let a := gradient f x
  let b := gradient g x
  let d := r • a + t • b
  have h : outer d d = r^2 • outer a a + (r*t) • symOuter a b + t^2 • outer b b := by
    refine diag_ext (outer_psd _).isHermitian
      ((((outer_psd _).isHermitian.smul (star_trivial _)).add
        ((symOuter_symm _ _).smul (star_trivial _))).add
        ((outer_psd _).isHermitian.smul (star_trivial _))) fun v => ?_
    rw [outer_form,form_add,form_smul,form_add,form_smul,form_smul,symOuter,form_add,
      outer_form,outer_form,outer_form,outer_form]
    simp only [d,inner_add_left,real_inner_smul_left]
    ring
  have ht := tr_mono (gMat_pos x) (Y:=0)
    (by simpa using outer_psd d : (outer d d - 0).PosSemidef)
  rw [map_zero,h,map_add,map_add,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at ht
  simp only [gradPair,a,b,symOuter,map_add] at ht ⊢
  linarith only [ht]

theorem pair_lower {B D : ℝ} (hb : 0 < B) (hd : 0 < D)
    (hf : gradPair f f x ≤ B^2) (hg : gradPair g g x ≤ D^2) :
    -(B*D) ≤ gradPair f g x := by
  apply le_of_mul_le_mul_left _ (show 0 < 2 * D * B by positivity)
  linarith only [pair_square f g x D B,mul_le_mul_of_nonneg_left hf (sq_nonneg D),
    mul_le_mul_of_nonneg_left hg (sq_nonneg B)]

end CapillaryLp.TraceEstimate
