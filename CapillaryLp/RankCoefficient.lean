import CapillaryLp.RankExpansion

/-! # The coefficient of the scalar differential inequality -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}


theorem form_ext {H Y : Mat n} (he : ∀ b c, form H b c = form Y b c) : H = Y := by
  ext i j
  simpa [form,e,Matrix.mulVec,dotProduct] using he (e j) (e i)

theorem Hess_mul (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    Hess (u*v) x = v x • Hess u x +
      (u x • Hess v x + symOuter (gradient u x) (gradient v x)) := by
  apply form_ext
  intro b c
  rw [form_Hess (show ContDiffAt ℝ 2 (u*v) x from hu.mul hv),form_add,form_smul,form_add,form_smul,symOuter_form,
    form_Hess hu,form_Hess hv,inner_gradient_left,inner_gradient_left,
    inner_gradient_left,inner_gradient_left]
  change D2 (fun y => u y * v y) x b c = _
  rw [D2_mul hu hv]
  ring

theorem gradient_directionForm (x a : E n) :
    gradient (directionForm a) x = act (fderiv ℝ (Hess w) x a) a := by
  apply ext_inner_right ℝ
  intro b
  rw [inner_gradient_left,inner_act,form_D_Hess (w_cd3 x),directionForm_D,
    D3_right (w_cd3 x) a a b,D3_left (w_cd3 x) a b]

def productPart (x a : E n) (t : ℝ) (z : E n) :=
  t • DD (Hess w) x a a + symOuter z (act (fderiv ℝ (Hess w) x a) a)

theorem Hess_productPart (ht : LowerTest u ψ x a) {r t : ℝ} {z : E n}
    (hp : ψ x = r*t) (hz : gradient ψ x = r • z) :
    Hess (ψ * directionForm a) x =
      D2 w x a a • Hess ψ x + r • productPart x a t z := by
  rw [Hess_mul ht.smooth (directionForm_cd x a),gradient_directionForm,hp,hz,
    symOuter_smul,← smul_smul,← smul_add,productPart]
  rw [show DD (Hess w) x a a = Hess (directionForm a) x from Hess_commute (w_cd4 x) a a]
  rfl

def rankCoeff (k : ℕ) (d : ℝ) (f u : E n → ℝ) (x a : E n) (r t : ℝ) (z : E n) :=
  (expansion k u x a r t z + powerRatio d f u x * d / u x * (t * D2 w x a a) -
    lin k x (Hess u x) (productPart x a t z)) / D2 w x a a

theorem RankEquation.test_coeff (h : RankEquation R k d f u) (hx : ‖x‖ < R)
    (ht : LowerTest u ψ x a) {r t : ℝ} {z : E n} (hp : ψ x = r*t)
    (hz : gradient ψ x = r • z) :
    lin k x (Hess u x) (Hess ψ x) ≤ rankCoeff k d f u x a r t z * r := by
  have he := h.test_ineq hx ht
  rw [h.expansion_eq (mem_disk.mpr hx.le) ht hp hz,Hess_productPart ht hp hz,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,hp] at he
  rw [rankCoeff,div_mul_eq_mul_div,le_div_iff₀ (D2_w_pos x ht.ne)]
  linarith only [he]


end CapillaryLp

