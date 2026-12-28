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
  have hs : C2 R (support u) := fun _ hx => support_cd2 (hu _ hx)
  obtain ⟨x,hx,hmin⟩ := (disk_compact n R).exists_isMinOn ⟨0,zero_mem_disk n hR.le⟩ hs.cont
  have hp' : 0 < support u x := div_pos (hp _ hx) (w_pos x)
  have hi : ‖x‖ < R := by
    refine lt_of_le_of_ne (mem_disk.mp hx) fun he => ?_
    have hb := min_radial_nonpos (hs.diff hx) hx (fun _ hy => hmin hy)
    have hm := (mu_iff hR (hs.diff hx)).mpr (by rw [lift_support]; exact hr x he)
    rw [mu,map_smul,smul_eq_mul] at hm
    exact (mul_pos (inv_pos.mpr hR) hp').not_ge (hm ▸
      mul_nonpos_of_nonneg_of_nonpos (div_nonneg (sq_nonneg _) hR.le) hb)
  have hl : IsLocalMin (support u) x := by
    filter_upwards [closedBall_mem_nhds_of_mem (show x ∈ ball (0:E n) R by simpa [mem_ball])]
      with y hy
    exact hmin hy
  refine ⟨x,hi,Hess_pos (hu _ hx) fun a ha => ?_⟩
  have hτ : 0 < tau (support u) x a a := by
    have hh := form_nn (local_min_psd (hs _ hx) hl) a
    rw [form_Hess (hs _ hx)] at hh
    rw [tau,covHess,hl.fderiv_eq_zero,show (0 : E n →L[ℝ] ℝ) (connection x a a) = 0 from rfl,sub_zero]
    exact add_pos_of_nonneg_of_pos hh (mul_pos hp' (metric_pos _ ha))
  rw [tau_support (hu _ hx)] at hτ
  rwa [lt_div_iff₀ (w_pos x),zero_mul] at hτ

end CapillaryLp
