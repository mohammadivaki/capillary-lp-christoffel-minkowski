import CapillaryLp.TraceSpherical

/-! # The rough Laplacian of the tensor of principal radii -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n : ℕ} {R : ℝ} {u : E n → ℝ} {x : E n}

/-- The Christoffel symbols of the round metric in the centered chart. -/
def centeredConnection (x z a b : E n) :=
  -(fderiv ℝ (pull x w) z a / pull x w z) • b -
    (fderiv ℝ (pull x w) z b / pull x w z) • a

theorem centeredConnection_zero (x a b : E n) : centeredConnection x 0 a b = 0 := by
  simp [centeredConnection,D_pull_w_zero]

def connectionD (x a c b : E n) :=
  deriv (fun t : ℝ => centeredConnection x (t • a) c b) 0

theorem connectionD_eq (x a c b : E n) :
    connectionD x a c b = -(metric x a c) • b - metric x a b • c := by
  have hw := pull_cd0 (w_cd2 x)
  have he (v : E n) :
      HasDerivAt (fun t : ℝ => fderiv ℝ (pull x w) (t • a) v / pull x w (t • a))
        (metric x a v) 0 := by
    have hh := (D2_line (cd2_diffD hw) a v).div (fderiv_line (cd2_diff hw) a)
      (by simp [(w_pos x).ne'])
    simp [D_pull_w_zero,D2_pull_zero (w_cd2 x),mul_comm] at hh
    rw [metric_eq,show D2 w x a v / w x = w x * D2 w x a v / w x ^ 2 by
      have := w_pos x
      field_simp]
    exact hh
  exact (((he c).neg.smul_const b).sub ((he b).smul_const c)).deriv

/-- Symmetrization in the derivative indices leaves the contraction unchanged.
At the center the connection vanishes, and its derivatives act on both tensor indices. -/
def tauSecond (u : E n → ℝ) (x b : E n) : Mat n :=
  Matrix.of fun i j =>
    D2 (fun z => D2 (pull x u) z b b / pull x w z) 0 (e i) (e j) -
    tau (support u) x b (connectionD x (e i) (e j) b) -
    tau (support u) x b (connectionD x (e j) (e i) b)

theorem tauSecond_eq (hu : ContDiffAt ℝ 2 u x) (b : E n) :
    tauSecond u x b =
      Hess (fun z => D2 (pull x u) z b b / pull x w z) 0 +
      (2 * tau (support u) x b b) • gMat x +
      ((w x ^ 2)⁻¹) • symOuter (act (Hess u x) b) (act (Hess w x) b) := by
  ext i j
  have he : symOuter (act (Hess u x) b) (act (Hess w x) b) i j =
      D2 w x b (e j) * D2 u x b (e i) + D2 u x b (e j) * D2 w x b (e i) := by
    have h := show form (symOuter (act (Hess u x) b) (act (Hess w x) b)) (e j) (e i) = _
      from form_add _ _ _ _
    rw [outer_form,outer_form,inner_act,inner_act,inner_act,inner_act,
      form_Hess hu,form_Hess hu,form_Hess (w_cd2 x),form_Hess (w_cd2 x)] at h
    simpa [form,e,Matrix.mulVec,dotProduct] using h
  simp only [tauSecond,of_apply,connectionD_eq,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Hess_apply,gMat,tau_support hu,he,map_sub,map_smul,metric_eq]
  have hw := (w_cd2 x).isSymmSndFDerivAt (by norm_num)
  rw [show D2 w x (e j) (e i) = D2 w x (e i) (e j) from hw.eq _ _,
    show D2 w x (e i) b = D2 w x b (e i) from hw.eq _ _,
    show D2 w x (e j) b = D2 w x b (e j) from hw.eq _ _]
  have := w_pos x
  field_simp
  ring

def tauLaplacian (u : E n → ℝ) (x b : E n) := tr (gMat x) (tauSecond u x b)

theorem tauSecond_form (hu : ContDiffAt ℝ 4 u x) (b a : E n) :
    form (tauSecond u x b) a a =
      D2 (fun z => D2 (pull x u) z b b / pull x w z) 0 a a +
      2 * (metric x a a * tau (support u) x b b + metric x b a * tau (support u) x b a) := by
  have hc : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have he : ContDiffAt ℝ 2 (fun z => D2 (pull x u) z b b) 0 :=
    cd4_pair (pull_cd0 hu) b b
  have hd : ContDiffAt ℝ 2 (fun z => D2 (pull x u) z b b / pull x w z) 0 := he.div (pull_cd0 (w_cd2 x)) (by simp [(w_pos x).ne'])
  rw [tauSecond_eq hc,gMat_eq,form_add,form_smul,form_add,form_smul,form_smul,form_Hess hd,
    symOuter,form_add,outer_form,outer_form,inner_act,inner_act,form_Hess (w_cd2 x),
    form_Hess (w_cd2 x),form_Hess hc,tau_support hc,tau_support hc,metric_eq,metric_eq]
  have := w_pos x
  field_simp
  ring

theorem tau_laplace (hn : 1 ≤ n) (hu : ContDiffAt ℝ 4 u x) (b : E n) :
    tauLaplacian u x b =
      D2 (fun z => tr (Hess w x) (Hess (pull x u) z)) 0 b b +
      (n+2) * tau (support u) x b b := by
  let V := pull x w
  let U := fun z => D2 (pull x u) z b b
  let T := fun z => U z / V z
  have hc : ContDiffAt ℝ 2 u x := hu.of_le (by norm_num)
  have hv : ContDiffAt ℝ 2 V 0 := pull_cd0 (w_cd2 x)
  have hu' : ContDiffAt ℝ 2 U 0 :=
    cd4_pair (pull_cd0 hu) b b
  have hp : 0 < V 0 := by simp [V,w_pos]
  have ht : ContDiffAt ℝ 2 T 0 := hu'.div hv hp.ne'
  have he : (fun z => V z * T z) =ᶠ[𝓝 0] U := by
    filter_upwards [hv.continuousAt.eventually_ne hp.ne'] with z hz
    exact mul_div_cancel₀ _ hz
  have h₀ : T 0 = tau (support u) x b b := by
    unfold T V U
    rw [D2_pull_zero hc,pull_zero,tau_support hc]
  have hm : Hess U 0 = w x • Hess T 0 + tau (support u) x b b • Hess w x := by
    ext i j
    rw [Hess_apply,show D2 U 0 = D2 (fun z => V z * T z) 0 from (D2V_congr he).symm,
      D2_mul hv ht,h₀]
    simp [V,D_pull_w_zero,D2_pull_zero (w_cd2 x),mul_comm]
  have hh := Hess_w_pos x
  rw [tauLaplacian,metric_trace hn,tauSecond_eq hc,linear_commute (pull_cd0 hu)]
  change w x * tr (Hess w x) (Hess T 0 + _ + _) = tr (Hess w x) (Hess U 0) + _
  rw [hm,gMat_eq,map_add,map_add,map_smul,map_smul,map_smul,map_add,map_smul,map_smul,
    tr_self hn hh,tr_mixed_outer hn hh,inner_act,form_Hess hc,tau_support hc]
  simp only [smul_eq_mul]
  have := w_pos x
  field_simp
  ring

theorem sigma_one_cd (hn : 1 ≤ n) (hu : ContDiffAt ℝ 4 u x) :
    ContDiffAt ℝ 2 (sigma 1 u) x := by
  let G := fun d : Mat n × Mat n => tr d.2 d.1
  have hh : sigma 1 u = G ∘ (fun y => (Hess u y,Hess w y)) := funext fun _ => (tr_Hess hn _ _).symm
  rw [hh]
  have hg : ContDiffAt ℝ 2 G (Hess u x,Hess w x) := tr_cd hn (Hess_w_pos x) (Hess u x)
  exact hg.comp (g:=G) x ((cd4_Hess hu).prodMk (cd4_Hess (w_cd4 x)))

end CapillaryLp.TraceEstimate
