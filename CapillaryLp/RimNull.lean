import CapillaryLp.Rim
import CapillaryLp.Radial

/-! # Null directions of a convex function with the Robin boundary condition -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

def C3 (R : ℝ) (u : E n → ℝ) : Prop := ∀ x ∈ disk n R, ContDiffAt ℝ 3 u x
def C4 (R : ℝ) (u : E n → ℝ) : Prop := ∀ x ∈ disk n R, ContDiffAt ℝ 4 u x

theorem C4.c3 (hu : C4 R u) : C3 R u := fun _ hy => cd4_to3 (hu _ hy)

theorem C3.c2 (hu : C3 R u) : C2 R u := fun _ hy => cd3_to2 (hu _ hy)

theorem split_radial (hR : 0 < R) (hx : ‖x‖ = R) (a : E n) :
    ∃ b : E n, ∃ t : ℝ, ⟪x,b⟫ = 0 ∧ a = b + t • x := by
  refine ⟨a - (⟪x,a⟫/R^2) • x,⟪x,a⟫/R^2,?_,by abel⟩
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hx,
    div_mul_cancel₀ _ (by positivity),sub_self]

theorem split_bil {b : E n} {B : Bil n} (hb : B b x = 0) (hb' : B x b = 0) (t : ℝ) :
    B (b+t • x) (b+t • x) = B b b + t^2 * B x x := by
  simp [hb,hb',pow_two,mul_assoc]

theorem split_D2 (hR : 0 < R) (hc : C2 R u) (hr : Robin R u) (hx : ‖x‖ = R)
    {b : E n} (hb : ⟪x,b⟫ = 0) (t : ℝ) :
    D2 u x (b+t • x) (b+t • x) = D2 u x b b + t^2 * D2 u x x x := by
  have hm := mem_disk.mpr hx.le
  have he := robin_cross hR (hc _ hm) hr hx hb
  exact split_bil he ((hc.symm hm _ _).trans he) t

structure ConvexRobin (R : ℝ) (u : E n → ℝ) : Prop where
  reg : C3 R u
  robin : Robin R u
  nn : ∀ y ∈ disk n R, ∀ b : E n, 0 ≤ D2 u y b b

namespace ConvexRobin

variable {a : E n}

theorem null_deriv (hu : ConvexRobin R u) (hx : x ∈ disk n R) (ha : D2 u x a a = 0) :
    D3 u x x a a ≤ 0 := by
  rw [← D_pair (hu.reg _ hx)]
  exact min_radial_nonpos (D2_diff_pair (hu.reg _ hx) a a) hx
    (fun y hy => ha.le.trans (hu.nn y hy a))

theorem radial_null (hu : ConvexRobin R u) (hR : 0 < R) (hx : ‖x‖ = R)
    (ha : a ≠ 0) (he : D2 u x a a = 0) : D2 u x x x = 0 := by
  have hm := mem_disk.mpr hx.le
  by_contra hn
  have hp := lt_of_le_of_ne (hu.nn x hm x) (Ne.symm hn)
  obtain ⟨b,t,hb,rfl⟩ := split_radial hR hx a
  rw [split_D2 hR hu.reg.c2 hu.robin hx hb] at he
  have ht : t = 0 := by
    by_contra ht
    exact (add_pos_of_nonneg_of_pos (hu.nn x hm b) (mul_pos (sq_pos_of_ne_zero ht) hp)).ne' he
  subst t
  simp only [zero_smul,add_zero,zero_pow (by decide : 2 ≠ 0),zero_mul] at ha he
  have hd := hu.null_deriv hm he
  rw [robin_tangent hR hu.reg hu.robin hx hb,he,sub_zero] at hd
  exact hd.not_gt (mul_pos (div_pos (sq_pos_of_pos (norm_pos_iff.mpr ha)) (sq_pos_of_pos hR)) hp)

theorem derivative_cross (hu : ConvexRobin R u) (hR : 0 < R) (hx : ‖x‖ = R)
    (he : D2 u x x x = 0) (ha : ⟪x,a⟫ = 0) : D3 u x x a x = 0 := by
  have hc := hu.reg x (mem_disk.mpr hx.le)
  rw [D3_left hc,← D_pair hc]
  exact rim_min hR (D2_diff_pair hc x x) hx ha
    (fun y hy => he.le.trans (hu.nn y (mem_disk.mpr hy.le) x))

theorem derivative_upper (hu : ConvexRobin R u) (hR : 0 < R) (hx : ‖x‖ = R)
    (he : D2 u x x x = 0) (a : E n) : D3 u x x a a ≤ - D2 u x a a := by
  have hm := mem_disk.mpr hx.le
  obtain ⟨b,t,hb,rfl⟩ := split_radial hR hx a
  have hd := hu.derivative_cross hR hx he hb
  rw [split_bil hd ((D3_right (hu.reg _ hm) _ _ _).trans hd),
    split_D2 hR hu.reg.c2 hu.robin hx hb,robin_tangent hR hu.reg hu.robin hx hb,he]
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (hu.null_deriv hm he)]

end ConvexRobin

end CapillaryLp

