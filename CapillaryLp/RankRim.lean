import CapillaryLp.RankDifferential

/-! # The radial null direction has zero normal derivative -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}

namespace RankEquation

theorem boundary_order (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (he : D2 u x x x = 0) : (-(fderiv ℝ (Hess u) x x) - Hess u x).PosSemidef := by
  have hm := mem_disk.mpr hx.le
  have hc := h.reg.c3 _ hm
  refine psd_form ((D_Hess_symm hc x).neg.sub (h.psd hm).isHermitian) fun b => ?_
  rw [form_sub,form_Hess (cd3_to2 hc)]
  have hn : form (-(fderiv ℝ (Hess u) x x)) b b = -D3 u x x b b := by
    rw [← form_D_Hess hc]
    exact map_neg (evalForm b b) _
  rw [hn]
  linarith only [h.convex.derivative_upper h.radius hx he b]

theorem boundary_eq (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (he : D2 u x x x = 0) : fderiv ℝ (Hess u) x x = - Hess u x := by
  have hm := mem_disk.mpr hx.le
  have hh := h.psd hm
  have hl := h.level _ hm
  have hp := h.boundary_order hx he
  have ha := null_act (a := x) hh (by rw [form_Hess (h.reg.c3.c2 _ hm),he])
  have hc : correction x (Hess u x) x = 0 := by
    simp [correction,ha,symOuter,outer]
  have hb := h.rhs_rim hx
  rw [h.derivative hm x,hc,map_zero,neg_zero,zero_sub,← h.eqn _ hm,
    ← lin_self h.degree h.dim.le hl] at hb
  have hz : lin k x (Hess u x) (-(fderiv ℝ (Hess u) x x) - Hess u x) = 0 := by
    refine le_antisymm ?_ (lin_nn h.degree h.dim.le hh hl hp)
    rw [map_sub,map_neg]
    exact sub_nonpos.mpr hb
  have hd := lin_eq_zero h.degree h.dim hh hl hp hz
  exact neg_eq_iff_eq_neg.mp (sub_eq_zero.mp hd)

theorem boundary_null (h : RankEquation R k d f u) (hx : ‖x‖ = R)
    (ha : a ≠ 0) (he : D2 u x a a = 0) : D2 u x x x = 0 ∧ D3 u x x x x = 0 := by
  have hr := h.convex.radial_null h.radius hx ha he
  have hc := h.reg.c3 _ (mem_disk.mpr hx.le)
  refine ⟨hr,?_⟩
  rw [← form_D_Hess hc,h.boundary_eq hx hr]
  exact (map_neg (evalForm x x) _).trans (by
    change -form (Hess u x) x x = _
    rw [form_Hess (cd3_to2 hc),hr,neg_zero])

end RankEquation

end CapillaryLp

