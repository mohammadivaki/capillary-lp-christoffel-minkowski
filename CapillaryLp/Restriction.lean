import CapillaryLp.Schur
import CapillaryLp.VectorVariation
import CapillaryLp.RankDifferential

/-! # The restriction of the third derivative to the complementary directions -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}

def gradientPart (x a g : E n) :=
  g - (⟪g,a⟫ / D2 w x a a) • act (Hess w x) a

def omitted (x a : E n) (t : ℝ) (g : E n) :=
  t • (fderiv ℝ (Hess w) x a) + symOuter (act (Hess w x) a) g -
    (⟪g,a⟫ / D2 w x a a) • outer (act (Hess w x) a) (act (Hess w x) a)

def restricted (u ψ : E n → ℝ) (x a : E n) :=
  fderiv ℝ (Hess u) x a - omitted x a (ψ x) (gradient ψ x)

theorem hermitian_smul {H : Mat n} (hh : H.IsHermitian) (t : ℝ) : (t • H).IsHermitian := by
  rw [IsHermitian,conjTranspose_smul,star_trivial,hh.eq]

theorem restricted_symm (hu : ContDiffAt ℝ 3 u x) (ψ : E n → ℝ) (a : E n) :
    (restricted u ψ x a).IsHermitian :=
  (D_Hess_symm hu a).sub
    (((hermitian_smul (D_Hess_symm (w_cd3 x) a) _).add (symOuter_symm _ _)).sub
      (hermitian_smul (outer_psd _).isHermitian _))

theorem restricted_form (hu : ContDiffAt ℝ 3 u x) (ψ : E n → ℝ) (a b c : E n) :
    form (restricted u ψ x a) b c +
      ⟪act (Hess w x) a,b⟫ * ⟪gradientPart x a (gradient ψ x),c⟫ =
    D3 u x b a c - ψ x * D3 w x b a c - fderiv ℝ ψ x b * D2 w x a c := by
  rw [restricted,omitted,form_sub,form_sub,form_add,form_smul,form_smul,
    symOuter_form,outer_form,form_D_Hess hu,form_D_Hess (w_cd3 x),
    gradientPart,inner_sub_left,real_inner_smul_left,D3_left hu a b,D3_left (w_cd3 x) a b,
    inner_gradient_left,inner_act _ a c,form_Hess (w_cd2 x)]
  ring

namespace LowerTest

theorem hess_pos (h : LowerTest u ψ x a) (hu : ContDiffAt ℝ 2 u x) :
    (Hess u x).PosDef :=
  Hess_pos hu fun _ hb => (mul_pos h.pos (D2_w_pos _ hb)).trans_le (h.bound.self_of_nhds _)

theorem principal (h : LowerTest u ψ x a) (hu : ContDiffAt ℝ 2 u x) :
    act (Hess u x) a = ψ x • act (Hess w x) a := by
  have hp : (Hess u x - ψ x • Hess w x).PosSemidef := by
    refine psd_form ((h.hess_pos hu).isHermitian.sub ((Hess_w_pos x).smul h.pos).isHermitian)
      fun b => ?_
    rw [form_sub,form_Hess hu,form_smul,form_Hess (w_cd2 x)]
    exact sub_nonneg.mpr (h.bound.self_of_nhds b)
  have he := null_act (a := a) hp (by
    rw [form_sub,form_Hess hu,form_smul,form_Hess (w_cd2 x),h.contact,sub_self])
  change action n (Hess u x - ψ x • Hess w x) a = 0 at he
  rw [map_sub,map_smul] at he
  exact sub_eq_zero.mp he

theorem restricted_null (h : LowerTest u ψ x a) (hu : ContDiffAt ℝ 3 u x) :
    act (restricted u ψ x a) a = 0 := by
  have hz : ⟪gradientPart x a (gradient ψ x),a⟫ = 0 := by
    rw [gradientPart,inner_sub_left,real_inner_smul_left,inner_act,form_Hess (w_cd2 x),
      div_mul_cancel₀ _ (D2_w_pos x h.ne).ne',sub_self]
  apply ext_inner_right ℝ
  intro b
  have he := restricted_form hu ψ a b a
  rw [hz,mul_zero,add_zero,h.grad hu] at he
  rw [inner_act,inner_zero_left,form_symm (restricted_symm hu ψ a)]
  linarith only [he]

theorem third_bound (h : LowerTest u ψ x a) (hu : ContDiffAt ℝ 3 u x) :
    act (fderiv ℝ (Hess u) x a) a =
      D2 w x a a • gradient ψ x + ψ x • act (fderiv ℝ (Hess w) x a) a := by
  apply ext_inner_right ℝ
  intro b
  rw [inner_add_left,real_inner_smul_left,real_inner_smul_left,inner_gradient_left,inner_act,
    inner_act,form_D_Hess hu,form_D_Hess (w_cd3 x),D3_right hu a a b,D3_left hu a b,
    D3_right (w_cd3 x) a a b,D3_left (w_cd3 x) a b,h.grad hu]
  ring

end LowerTest

end CapillaryLp

