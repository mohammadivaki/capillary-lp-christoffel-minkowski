import CapillaryLp.GraphDuality
import CapillaryLp.RankOne
import CapillaryLp.GradientImage
import CapillaryLp.Maclaurin
import CapillaryLp.PrescribedBounds

/-! # The graph Hessian, its reciprocal determinant and the Gauss curvature bound -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory
namespace Rotation

variable {a b c t r p Q H l M : ℝ} {φ : E n → ℝ}

theorem determinant_product (hf : Potential Ω f) (hg : SmoothInverse Ω (gradient f) G)
    (hx : x ∈ Ω) :
    (Hess f x).det * (Hess (legendre f G) (gradient f x)).det = 1 := by
  rw [← grad_det (hf.cd2 hx),← grad_det ((hg.legendre_smooth hf hx).of_le (by simp)),
    (hg.grad_eq_near hf hx).fderiv_eq]
  have he : (fderiv ℝ (gradient f) x).toLinearMap.comp
      (fderiv ℝ G (gradient f x)).toLinearMap = LinearMap.id :=
    LinearMap.ext (hg.inverse_deriv hx)
  change LinearMap.det _ * LinearMap.det _ = _
  rw [← LinearMap.det_comp,he,LinearMap.det_id]

theorem determinant_bound (hn : 0 < n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap R u) (hx : x ∈ disk n R) (ht : 0 < t)
    (hb : t^k * sigma k u x ≤ (n.choose k:ℝ)) :
    t^n * (Hess u x).det ≤ (Hess w x).det := by
  have hc : 0 < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hd := (Hess_w_pos x).det_pos
  have hx' := hu.Hess_posDef hx
  have hm := md_maclaurin (hx'.smul ht) (Hess_w_pos x) hn le_rfl hkn
  rw [md_top,Matrix.det_smul,Fintype.card_fin,md_smul _ hkn] at hm
  have hh : t^k * md k (Hess u x) (Hess w x) ≤ (Hess w x).det := by
    rw [sigma,← mul_div_assoc,div_le_iff₀ hd] at hb
    apply le_of_mul_le_mul_left _ hc
    exact (by rw [mul_left_comm]; exact hb)
  have he := hm.trans (pow_le_pow_left₀ (mul_nonneg (pow_nonneg ht.le _)
    (md_pos hx' (Hess_w_pos x) k).le) hh n)
  rw [show (Hess w x).det^n = (Hess w x).det^(n-k) * (Hess w x).det^k by
    rw [← pow_add,Nat.sub_add_cancel hkn]] at he
  exact le_of_pow_le_pow_left₀ (show k ≠ 0 by omega) hd.le (le_of_mul_le_mul_left he (pow_pos hd _))

def curvature (f : E n → ℝ) (x : E n) :=
  (Hess f x).det / w (gradient f x)^(n+2)

theorem graph_curvature (hu : Cap R u) (hs : Smooth R u)
    (hg : SmoothInverse (disk n R) (gradient u) G) (hx : x ∈ disk n R) :
    curvature (legendre u G) (gradient u x) =
      (Hess w x).det / (Hess u x).det := by
  rw [curvature,hg.grad_eq (hu.potential hs) hx,det_Hess_w,div_eq_mul_inv]
  have he := determinant_product (hu.potential hs) hg hx
  have hd := (hu.Hess_posDef hx).det_pos
  rw [eq_div_iff hd.ne',mul_right_comm, mul_comm _ (Hess u x).det,he,one_mul]

theorem lower_graph (hk : 1 ≤ k) (hkn : k ≤ n) (hu : Cap R u) (hs : Smooth R u)
    (hg : SmoothInverse (disk n R) (gradient u) G) (hx : x ∈ disk n R) (ht : 0 < t)
    (hb : t^k * sigma k u x ≤ (n.choose k:ℝ)) :
    t^n ≤ curvature (legendre u G) (gradient u x) ∧
      t^n ≤ (Hess (legendre u G) (gradient u x)).det := by
  have hc := determinant_bound (by omega) hk hkn hu hx ht hb
  have he : t^n ≤ curvature (legendre u G) (gradient u x) := by
    rw [graph_curvature hu hs hg hx,le_div_iff₀ (hu.Hess_posDef hx).det_pos]
    exact hc
  refine ⟨he,?_⟩
  rw [curvature,le_div_iff₀ (pow_pos (w_pos _) _)] at he
  exact (le_mul_of_one_le_right (pow_pos ht _).le (one_le_pow₀ (one_le_w _))).trans he


end Rotation

end CapillaryLp

