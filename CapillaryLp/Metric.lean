import CapillaryLp.Product

/-! # The round metric, connection and second fundamental form in the affine chart -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

def dot (p q : Space n) := ⟪p.1,q.1⟫ + p.2 * q.2

theorem dot_add (p q r : Space n) : dot p (q+r) = dot p q + dot p r := by
  simp only [dot,Prod.fst_add,Prod.snd_add,inner_add_right,mul_add]
  ring

theorem dot_smul (p q : Space n) (t : ℝ) : dot p (t • q) = t * dot p q := by
  simp only [dot,Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,smul_eq_mul]
  ring

theorem dot_normal (p : Space n) (x : E n) : dot p (normal x) = plane p x / w x := by
  simp only [normal,dot,plane,real_inner_smul_right,div_eq_mul_inv]
  ring

theorem dot_point (u : E n → ℝ) (x : E n) : dot (point u x) (normal x) = u x / w x := by
  rw [dot_normal,plane_point_self]

theorem dot_tangent (hu : ContDiffAt ℝ 2 u x) (a : E n) :
    dot (fderiv ℝ (point u) x a) (normal x) = 0 := by
  rw [dot_normal,D_point_normal hu,zero_div]

theorem normal_eq_point (n : ℕ) : (normal : E n → Space n) = point w := by
  funext x
  have hg : gradient w x = (w x)⁻¹ • x := by
    apply ext_inner_right ℝ
    intro a
    rw [inner_gradient_left,D_w,real_inner_smul_left,div_eq_mul_inv,mul_comm]
  have hh : height w x = (w x)⁻¹ := by
    rw [height,D_w,real_inner_self_eq_norm_sq]
    have := w_pos x
    field_simp
    linarith [w_sq x]
  simp [normal,point,hg,hh]

theorem normal_smooth (n : ℕ) : ContDiff ℝ ∞ (normal (n := n)) := by
  have h := w_smooth (n := n) |>.inv (fun x => (w_pos x).ne')
  exact (h.smul contDiff_id).prodMk h

theorem normal_cd2 (x : E n) : ContDiffAt ℝ 2 normal x :=
  ((normal_smooth n).of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt

def chartLine (x : E n) : Space n := (x,1)

theorem chartLine_eq (n : ℕ) :
    (fun x : E n => w x • normal x) = chartLine := by
  funext x
  simp [normal,chartLine,smul_smul,(w_pos x).ne']

theorem chartLine_D (x : E n) :
    fderiv ℝ chartLine x = (ContinuousLinearMap.id ℝ (E n)).prod 0 :=
  ((hasFDerivAt_id x).prodMk (hasFDerivAt_const (1:ℝ) x)).fderiv

theorem chartLine_D2 (x a b : E n) : D2V chartLine x a b = 0 := by
  unfold D2V
  rw [show fderiv ℝ (chartLine (n := n)) = fun _ => (ContinuousLinearMap.id ℝ (E n)).prod 0 from funext chartLine_D]
  simp

theorem normal_D (x a : E n) :
    w x • fderiv ℝ normal x a + fderiv ℝ w x a • normal x = (a,0) := by
  have h := chartLine_D x
  rw [← chartLine_eq,fderiv_fun_smul (w_diff _) (cd2_diff (normal_cd2 _))] at h
  exact congrArg (fun l : E n →L[ℝ] Space n => l a) h

/-- The pullback of the metric of the unit sphere. -/
def metric (x a b : E n) := dot (fderiv ℝ normal x a) (fderiv ℝ normal x b)

theorem second_form (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    dot (fderiv ℝ (point u) x a) (fderiv ℝ normal x b) = D2 u x a b / w x := by
  have h := congrArg (dot (fderiv ℝ (point u) x a)) (normal_D x b)
  rw [dot_add,dot_smul,dot_smul,dot_tangent hu,mul_zero,add_zero] at h
  rw [eq_div_iff (w_pos x).ne',mul_comm,h]
  simp [dot,D_point hu,grad_pair hu]

theorem metric_eq (x a b : E n) : metric x a b = D2 w x a b / w x := by
  unfold metric
  nth_rw 1 [normal_eq_point n]
  exact second_form (w_cd2 x) a b

theorem metric_pos (x : E n) {a : E n} (ha : a ≠ 0) : 0 < metric x a a := by
  rw [metric_eq]
  exact div_pos (D2_w_pos _ ha) (w_pos x)

theorem Cap.second_form_pos (hu : Cap R u) (hx : x ∈ disk n R) {a : E n} (ha : a ≠ 0) :
    0 < dot (fderiv ℝ (point u) x a) (fderiv ℝ normal x a) := by
  rw [second_form (hu.reg _ hx)]
  exact div_pos (hu.pos _ hx a ha) (w_pos x)

/-- Christoffel symbols evaluated on a pair of constant vector fields. -/
def connection (x a b : E n) : E n :=
  -(fderiv ℝ w x a / w x) • b - (fderiv ℝ w x b / w x) • a

/-- The tangential and normal parts of the second derivative of the unit normal map. -/
theorem gauss_formula (x a b : E n) :
    D2V normal x a b = fderiv ℝ normal x (connection x a b) - metric x a b • normal x := by
  have h := D2V_smul (w_cd2 x) (normal_cd2 x) a b
  rw [chartLine_eq,chartLine_D2] at h
  rw [connection,map_sub,map_smul,map_smul,metric_eq]
  apply smul_right_injective (Space n) (w_pos x).ne'
  simp only [smul_sub,smul_smul,smul_neg,mul_div_cancel₀ _ (w_pos x).ne',neg_smul]
  rw [← sub_eq_zero,h]
  module


end CapillaryLp

