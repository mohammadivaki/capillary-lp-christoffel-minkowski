import CapillaryLp.RoundFootprint
import CapillaryLp.RotationalBound
import CapillaryLp.GraphCurvature
import CapillaryLp.QuadraticComparison

/-! # The height estimate from the graph of a rotational cap -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory
namespace Rotation

variable {a b c t r p Q H l M : ℝ} {φ : E n → ℝ}

theorem barrier_height (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Cap (Real.tan θ) u) (hs : Smooth (Real.tan θ) u) (he : EvenOn (Real.tan θ) u)
    (hr : 0 < r) (hf : footprint (Real.tan θ) u = disk n r) (ht : 0 < t)
    (hb : ∀ x ∈ disk n (Real.tan θ), t^k * sigma k u x ≤ (n.choose k:ℝ)) :
    t/2 * r^2 ≤ u 0 := by
  have hn : 0 < n := by omega
  have hx := zero_mem_disk n hθ.tan_pos.le
  obtain ⟨G,hG⟩ := (hu.potential hs).inverse
  have hg := hu.graph_dual hn hθ hs hG
  have hd : ∀ y ∈ interior (footprint (Real.tan θ) u), t^n ≤ (Hess (legendre u G) y).det := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := interior_subset hy
    exact (lower_graph hk hkn hu hs hG hx ht (hb _ hx)).2
  have hf' : ∀ y ∈ frontier (footprint (Real.tan θ) u), r ≤ ‖y‖ := by
    rw [hf,disk,frontier_closedBall _ hr.ne']
    exact fun y hy => (mem_sphere_zero_iff_norm.mp hy).ge
  have hh := comparison hn hg.potential hf' hr.le hg.boundary ht hd
    (show gradient u 0 ∈ footprint (Real.tan θ) u from mem_image_of_mem _ hx)
  rw [hG.legendre_value hx,height_zero,grad_pole hu hθ.tan_pos he,norm_zero] at hh
  linarith

theorem lower_radius (hθ : Acute θ) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hl' : l ≤ 1) (hq : Q ≤ p)
    (hu : Solves (Real.tan θ) k Q φ u) (he : EvenOn (Real.tan θ) u)
    (hs : Smooth (Real.tan θ) u) (hf : footprint (Real.tan θ) u = disk n r) (hn : 0 < n)
    (hφ : ∀ x ∈ disk n (Real.tan θ), l ≤ φ x) :
    minimumSupport n k θ l p / (1 + Real.tan θ) ≤ r := by
  obtain ⟨x,hx,hh⟩ := lemma_3_3 hθ hkn hp hl hl' hq hu hφ
  have ht := hθ.tan_pos
  rw [div_le_iff₀ (by positivity),mul_comm r]
  refine hh.trans ((support_le_radius hn hu.cap hf hx).trans ?_)
  rw [add_mul,one_mul]
  exact add_le_add le_rfl (height_le_radius hn hθ hu.cap hs he hf)

def heightConstant (n k : ℕ) (θ l H M p : ℝ) :=
  factor n k H M p / 2 * (minimumSupport n k θ l p / (1 + Real.tan θ))^2

theorem heightConstant_pos (hθ : Acute θ) (hkn : k ≤ n) (hl : 0 < l)
    (hH : 0 < H) (hM : 1 ≤ M) (p : ℝ) :
    0 < heightConstant n k θ l H M p := by
  have hc := factor_pos hkn hH hM p
  have hs := minimumSupport_pos hθ hkn hl p
  have ht := hθ.tan_pos
  unfold heightConstant
  positivity

theorem explicit_height (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hl' : l ≤ 1) (hH : 0 < H) (hM : 1 ≤ M) (hq : Q ∈ Icc 1 p)
    (hu : Solves (Real.tan θ) k Q φ u) (hs : Smooth (Real.tan θ) u)
    (he : RotationalSurface (sheet (Real.tan θ) u)) (hφ : Between (Real.tan θ) l H φ)
    (hm : ∀ x ∈ disk n (Real.tan θ), support u x ≤ M) :
    heightConstant n k θ l H M p ≤ u 0 := by
  have hn : 0 < n := by omega
  have ht := hθ.tan_pos
  have hev := (hu.cap.even_iff ht).mp he.even
  obtain ⟨r,_,hf⟩ := ball_footprint hn ht hu.cap he
  have hlr := lower_radius hθ hkn hp hl hl' hq.2 hu hev hs hf hn (fun x hx => (hφ x hx).1)
  have hc := factor_pos hkn hH hM p
  have hpos := div_pos (minimumSupport_pos hθ hkn hl p) (by positivity : 0 < 1 + Real.tan θ)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos.le hlr 2)
    (by positivity : 0 ≤ factor n k H M p / 2)).trans
      (barrier_height hθ hk hkn hu.cap hs hev (hpos.trans_le hlr) hf hc
        (fun _ hx => estimate hk hkn hH hM hu (fun x hx => (hφ x hx).2) hq hm hx))


end Rotation

end CapillaryLp

