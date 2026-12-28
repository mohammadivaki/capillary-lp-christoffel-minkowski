import CapillaryLp.RankEquation

/-! # A strictly convex point in the interior -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}

theorem positive_point (hR : 0 < R) (hu : C2 R u) (hp : Positive R u) (hr : Robin R u) :
    ∃ x : E n, ‖x‖ < R ∧ (Hess u x).PosDef := by
  obtain ⟨c,hc,_,hb⟩ := cont_lower hR hu.cont hp
  let m := c / (1 + R^2)
  have hm : 0 < m := by unfold m; positivity
  have he : m * R^2 < c := by
    unfold m
    field_simp
    linarith
  let g : E n → ℝ := u - m • quad
  have hq : C2 R (m • quad (n := n)) := fun _ _ => contDiffAt_const.smul (quad_cd2 _)
  have hg : C2 R g := fun y hy => (hu y hy).sub (hq y hy)
  obtain ⟨x,hx,hmin⟩ := (disk_compact n R).exists_isMinOn ⟨0,zero_mem_disk n hR.le⟩ hg.cont
  have hi : ‖x‖ < R := by
    refine lt_of_le_of_ne (mem_disk.mp hx) fun heq => ?_
    have hl := min_radial_nonpos (hg.diff hx) hx (fun _ hy => hmin hy)
    unfold g at hl
    rw [fderiv_sub (hu.diff hx) (hq.diff hx),fderiv_const_smul (cd2_diff (quad_cd2 x)) m] at hl
    change fderiv ℝ u x x - m * fderiv ℝ quad x x ≤ 0 at hl
    rw [hr x heq,← inner_gradient_left,quad_grad,id_eq,real_inner_self_eq_norm_sq,heq] at hl
    exact (he.trans_le (hb _ hx)).not_ge (sub_nonpos.mp hl)
  have hl : IsLocalMin g x := by
    filter_upwards [closedBall_mem_nhds_of_mem (show x ∈ ball (0:E n) R by simpa [mem_ball])]
      with y hy
    exact hmin hy
  have ho := local_min_psd (hg _ hx) hl
  unfold g at ho
  rw [Hess_sub (hu _ hx) (hq _ hx),Hess_smul (quad_cd2 x),quad_Hess] at ho
  have hd := (Matrix.PosDef.one.smul hm).add_posSemidef ho
  rw [add_sub_cancel] at hd
  exact ⟨x,hi,hd⟩

end CapillaryLp

