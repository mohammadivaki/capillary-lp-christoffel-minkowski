import CapillaryLp.LocalOrder
import CapillaryLp.PullWeight
import CapillaryLp.BoundaryEstimate

/-! # The test function for the largest principal radius in the interior -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {A : ℝ} {a z : E n} {k : ℕ}

theorem recenter_mem (hx : ‖x‖ < R) : ∀ᶠ z in 𝓝 0, recenter x z ∈ disk n R := by
  apply (recenter_cd0 (m := 1) x).continuousAt.eventually
  rw [recenter_zero]
  exact closedBall_mem_nhds_of_mem (by simpa [mem_ball])

theorem MaxRadius.pull_compare (hm : MaxRadius R A u x a) (hu : Cap R u)
    (hx : ‖x‖ < R) :
    ∀ᶠ z in 𝓝 0, D2 (pull x u) z a a ≤ A * (w x * D2 w x a a) / pull x w z := by
  filter_upwards [recenter_mem hx,factor_pos x] with z hz ht
  rw [mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pull_w_upper ht a) hm.pos.le)
  rw [D2_pull ht.ne' (hu.reg _ hz),D2_pull ht.ne' (w_cd2 _),mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (hm.bound _ hz _) ht.le

def linearArea (k : ℕ) (u : E n → ℝ) (x z : E n) :=
  slot k (Hess u x) (Hess w x) (Hess (pull x u) z)

theorem linearArea_cd (hu : ContDiffAt ℝ 4 u x) (k : ℕ) :
    ContDiffAt ℝ 2 (linearArea k u x) 0 :=
  (slot _ _ _).contDiff.contDiffAt.comp 0 (cd4_Hess (pull_cd0 hu))

theorem linearArea_zero (hu : ContDiffAt ℝ 2 u x) (hk : 1 ≤ k) (hkn : k ≤ n) :
    linearArea k u x 0 = area k u x := by
  rw [linearArea,Hess_pull_zero hu,slot_left hk hkn]
  rfl

theorem MaxRadius.interior_upper (hm : MaxRadius R A u x a) (hu : Cap R u)
    (hc : ContDiffAt ℝ 4 u x) (hx : ‖x‖ < R) (k : ℕ) :
    D2 (linearArea k u x) 0 a a ≤
      -(A * D2 w x a a / w x) * slot k (Hess u x) (Hess w x) (Hess w x) := by
  let c := A * (w x * D2 w x a a)
  have he : D2 (pull x u) 0 a a = c / pull x w 0 := by
    rw [D2_pull_zero (hu.reg _ hm.mem),pull_zero,hm.eq]
    unfold c
    have := w_pos x
    field_simp
  have hw := pull_cd0 (w_cd2 x)
  have hd : ContDiffAt ℝ 2 (fun p => c / pull x w p) 0 :=
    contDiffAt_const.div hw (by rw [pull_zero]; exact (w_pos x).ne')
  have hp := local_order (cd4_pair (pull_cd0 hc) a a) hd he (hm.pull_compare hu hx)
  rw [Hess_pull_barrier] at hp
  have hs := slot_mono (hu.Hess_posDef hm.mem).posSemidef (Hess_w_pos x).posSemidef hp k
  rw [map_smul,smul_eq_mul] at hs
  unfold linearArea
  rw [linear_commute (pull_cd0 hc)]
  have he' : c / w x^2 = A * D2 w x a a / w x := by
    unfold c
    have := w_pos x
    field_simp
  rwa [he'] at hs

end CapillaryLp

