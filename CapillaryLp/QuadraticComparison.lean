import CapillaryLp.LocalOrder
import CapillaryLp.Quadratic
import CapillaryLp.GraphDuality

/-! # The quadratic barrier for the Monge–Ampère inequality on the graph domain -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory
namespace Rotation

variable {a b c t r p Q H l M : ℝ} {φ : E n → ℝ}

theorem comparison_strict (h : Potential Ω f) (hr : ∀ y ∈ frontier Ω, r ≤ ‖y‖)
    (hr₀ : 0 ≤ r) (hb : ∀ y ∈ frontier Ω, f y = 0)
    (ht : 0 < t) (hd : ∀ y ∈ interior Ω, t^n < (Hess f y).det) (hx : x ∈ Ω) :
    f x ≤ t/2 * (‖x‖^2 - r^2) := by
  let g : E n → ℝ := t • quad
  have hg (y : E n) : ContDiffAt ℝ 2 g y := contDiffAt_const.smul (quad_cd2 y)
  have he (y : E n) : g y = t/2 * ‖y‖^2 := by
    simp only [g,Pi.smul_apply,smul_eq_mul,quad,real_inner_self_eq_norm_sq]
    ring
  have hc : ContinuousOn (g-f) Ω := fun y hy =>
    ((hg y).sub (h.cd2 hy)).continuousAt.continuousWithinAt
  obtain ⟨y,hy,hm⟩ := h.compact.exists_isMinOn ⟨x,hx⟩ hc
  by_cases hi : y ∈ interior Ω
  · have hh : IsLocalMin (g-f) y := hm.isLocalMin (mem_interior_iff_mem_nhds.mp hi)
    have ho := local_min_psd (u:=g-f) ((hg y).sub (h.cd2 hy)) hh
    rw [Hess_sub (hg y) (h.cd2 hy)] at ho
    have hh' := md_mono_left (Hess_pos (h.cd2 hy) (h.pos _ hy)).posSemidef
      Matrix.PosSemidef.one ho n
    rw [md_top,md_top,show Hess g y = t • (1 : Mat n) by
      rw [show g = t • quad from rfl,Hess_smul (quad_cd2 y),quad_Hess],
      Matrix.det_smul,Fintype.card_fin,Matrix.det_one,mul_one] at hh'
    exact ((hd y hi).not_ge hh').elim
  · have hy' : y ∈ frontier Ω := ⟨subset_closure hy,hi⟩
    have hh : (g-f) y ≤ (g-f) x := hm hx
    rw [Pi.sub_apply,Pi.sub_apply,he,he,hb _ hy'] at hh
    linarith only [hh,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₀ (hr _ hy') 2)
      (by positivity : 0 ≤ t/2)]

theorem comparison (hn : 0 < n) (h : Potential Ω f) (hr : ∀ y ∈ frontier Ω, r ≤ ‖y‖)
    (hr₀ : 0 ≤ r) (hb : ∀ y ∈ frontier Ω, f y = 0)
    (ht : 0 < t) (hd : ∀ y ∈ interior Ω, t^n ≤ (Hess f y).det) (hx : x ∈ Ω) :
    f x ≤ t/2 * (‖x‖^2 - r^2) := by
  have he : Tendsto (fun s : ℝ => s/2 * (‖x‖^2 - r^2)) (𝓝[<] t)
      (𝓝 (t/2 * (‖x‖^2 - r^2))) :=
    (show Continuous (fun s : ℝ => s/2 * (‖x‖^2 - r^2)) by fun_prop).continuousWithinAt.tendsto
  refine ge_of_tendsto he ?_
  filter_upwards [Ioo_mem_nhdsLT ht] with s hs
  exact comparison_strict h hr hr₀ hb hs.1
    (fun y hy => (pow_lt_pow_left₀ hs.2 hs.1.le hn.ne').trans_le (hd y hy)) hx


end Rotation

end CapillaryLp

