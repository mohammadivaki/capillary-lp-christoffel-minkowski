import CapillaryLp.RankCompare

/-! # The boundary point lemma for the least principal radius -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {c a b : E n} {r A C : ℝ} {k : ℕ} {d : ℝ} {f ψ : E n → ℝ}

theorem ball_min_direction (hd : DifferentiableAt ℝ u x) (hx : x ∈ closedBall c r)
    (hm : ∀ y ∈ closedBall c r, u x ≤ u y) : fderiv ℝ u x (x-c) ≤ 0 := by
  have hc : c ∈ closedBall c r := mem_closedBall_self
    ((dist_nonneg (x := x) (y := c)).trans (mem_closedBall.mp hx))
  have hl : 0 ≤ fderiv ℝ u x (c-x) := by
    apply along_nonneg (fderiv_line hd _)
    intro t ht
    simp only [zero_smul,add_zero]
    apply hm
    rw [show x + t • (c-x) = (1-t) • x + t • c by module]
    exact convex_closedBall c r hx hc (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  rw [← neg_sub c x,map_neg]
  exact neg_nonpos.mpr hl

theorem barrier_normal (hA : 0 < A) (hr : 0 < r) (hx : ‖x-c‖ = r) :
    fderiv ℝ (barrier A r c) x (x-c) < 0 := by
  rw [← inner_gradient_left,gradient_barrier,real_inner_smul_left,real_inner_smul_left,
    real_inner_self_eq_norm_sq,hx]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hA) (mul_pos (gaussian_pos _ _ _) (sq_pos_of_pos hr))

theorem RankEquation.hopf (h : RankEquation R k d f u)
    (hr : 0 < r) (hs : ‖c‖ + r ≤ R)
    (hp : ∀ x : E n, ‖x-c‖ < r → PosAt u x) (hx : ‖x-c‖ = r)
    (ha : a ≠ 0) (he : D2 u x a a = 0) :
    D3 u x (x-c) a a < 0 := by
  obtain ⟨A,t,hA,ht,hb⟩ := h.compare_barrier hr hs hp
  have hm : x ∈ closedBall c r := by rw [mem_closedBall,dist_eq_norm,hx]
  have hu := h.reg.c3 _ (ball_subset_disk hs hm)
  let F (z : E n) := D2 u z a a - t * barrier A r c z * D2 w z a a
  have hd := D2_diff_pair hu a a
  have hf := (cd2_diff (barrier_cd A r c x)).const_mul t
  have hg := D2_diff_pair (w_cd3 x) a a
  have hl : fderiv ℝ F x (x-c) ≤ 0 := by
    refine ball_min_direction (hd.sub (hf.mul hg)) hm fun y hy => ?_
    dsimp only [F]
    rw [he,barrier_zero A hx,mul_zero,zero_mul,sub_zero]
    exact sub_nonneg.mpr (hb _ hy a)
  unfold F at hl
  rw [fderiv_fun_sub hd (show DifferentiableAt ℝ (fun y => t * barrier A r c y * D2 w y a a) x from hf.mul hg),fderiv_fun_mul hf hg,
    show fderiv ℝ (fun y => t * barrier A r c y) x = _ from
      ((cd2_diff (barrier_cd A r c x)).hasFDerivAt.const_smul t).fderiv,
    barrier_zero A hx,mul_zero,zero_smul,zero_add] at hl
  simp [D_pair hu,-map_sub] at hl
  have hneg := mul_neg_of_pos_of_neg (D2_w_pos x ha)
    (mul_neg_of_pos_of_neg ht (barrier_normal hA hr hx))
  linarith only [hl,hneg]


end CapillaryLp

