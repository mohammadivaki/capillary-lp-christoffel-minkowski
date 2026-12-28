import CapillaryLp.PowerRatio
import CapillaryLp.Transport

/-! # The equation differentiated along a line -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}

theorem null_act {H : Mat n} (hp : H.PosSemidef) (he : form H a a = 0) : act H a = 0 := by
  have hh : H.mulVec a.ofLp = 0 := hp.dotProduct_mulVec_zero_iff.mp
    (by rw [star_trivial]; exact he)
  rw [act,hh]
  rfl

theorem hess_jet (hu : ContDiffAt ℝ 4 u x) (a : E n) :
    Jet (fun t => (x + t • a,Hess u (x+t • a)))
      (a,fderiv ℝ (Hess u) x a) (0,Hess (fun z => D2 u z a a) x) := by
  rw [← Hess_commute hu]
  exact (Jet.line x a).prod (Jet.along (cd4_Hess hu) a)

def composed (k : ℕ) (u : E n → ℝ) (x : E n) := recipSigma k x (Hess u x)

namespace RankEquation

set_option maxHeartbeats 600000 in
theorem composed_cd (h : RankEquation R k d f u) (hx : x ∈ disk n R) :
    ContDiffAt ℝ 2 (composed k u) x :=
  by
    let A (y : E n) := (y,Hess u y)
    have ha : ContDiffAt ℝ 2 A x := contDiffAt_id.prodMk (cd4_Hess (h.reg _ hx))
    have hg : ContDiffAt ℝ 2 (operator k) (A x) := recipSigma_cd (h.level _ hx)
    exact hg.comp x ha

theorem operator_jet (h : RankEquation R k d f u) (hx : x ∈ disk n R) (a : E n) :
    Jet (fun t => composed k u (x+t • a))
      (fderiv ℝ (operator k) (x,Hess u x) (a,fderiv ℝ (Hess u) x a))
      (DD (operator k) (x,Hess u x) (a,fderiv ℝ (Hess u) x a) (a,fderiv ℝ (Hess u) x a) -
        lin k x (Hess u x) (Hess (fun z => D2 u z a a) x)) := by
  have hc : ContDiffAt ℝ 2 (operator k) (x+(0:ℝ) • a,Hess u (x+(0:ℝ) • a)) := by
    rw [zero_smul,add_zero]
    exact recipSigma_cd (h.level _ hx)
  have he := (hess_jet (h.reg _ hx) a).comp hc
  rw [zero_smul,add_zero] at he
  rw [sub_eq_add_neg,← D_operator_H (h.level _ hx)]
  exact he

theorem derivative (h : RankEquation R k d f u) (hx : x ∈ disk n R) (a : E n) :
    fderiv ℝ (powerRatio d f u) x a =
      -lin k x (Hess u x) (correction x (Hess u x) a) -
        lin k x (Hess u x) (fderiv ℝ (Hess u) x a) := by
  have hd := (Jet.along (h.composed_cd hx) a).first.unique (h.operator_jet hx a).first
  have he : EqOn (composed k u) (powerRatio d f u) (disk n R) := fun _ hy => h.eqn _ hy
  rw [disk_deriv_eq h.radius hx (cd2_diff (h.composed_cd hx)) (cd2_diff (h.rhs_cd hx)) he] at hd
  rw [hd,show (a,fderiv ℝ (Hess u) x a) = (a,(0:Mat n)) + (0,fderiv ℝ (Hess u) x a) by simp,
    map_add,D_operator_x h.dim.le (h.psd hx).isHermitian (h.level _ hx),
    D_operator_H (h.level _ hx),D_operator_H (h.level _ hx),sub_eq_add_neg]

theorem second (h : RankEquation R k d f u) (hx : ‖x‖ < R) (a : E n) :
    D2 (powerRatio d f u) x a a =
      DD (operator k) (x,Hess u x) (a,fderiv ℝ (Hess u) x a) (a,fderiv ℝ (Hess u) x a) -
        lin k x (Hess u x) (Hess (fun z => D2 u z a a) x) := by
  have hm := mem_disk.mpr hx.le
  have he : powerRatio d f u =ᶠ[𝓝 x] composed k u := by
    filter_upwards [closedBall_mem_nhds_of_mem
      (show x ∈ ball (0:E n) R by simpa [mem_ball])] with y hy
    exact (h.eqn _ hy).symm
  have he' : D2 (powerRatio d f u) x = D2 (composed k u) x := D2V_congr he
  rw [he']
  exact (Jet.along (h.composed_cd hm) a).unique (h.operator_jet hm a)

end RankEquation

end CapillaryLp

