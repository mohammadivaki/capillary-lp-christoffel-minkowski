import CapillaryLp.RankCovariant
import CapillaryLp.RankShift

/-! # A strict barrier for the spherical viscosity inequality -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp

variable {n k : ℕ} {R d : ℝ} {u f ψ : E n → ℝ} {x a b : E n}

namespace RankEquation

variable {C r A : ℝ} {c : E n}

theorem linear_pos (h : RankEquation R k d f u) (hx : x ∈ disk n R) (ha : a ≠ 0) :
    0 < linear k u x (outer a a) := by
  rw [h.linear_eq hx]
  exact mul_pos (sq_pos_of_pos (h.value_pos hx)) (h.elliptic hx ha)

theorem barrier_contraction (k : ℕ) (u : E n → ℝ) (A r : ℝ) (c x : E n) :
    linear k u x (sphericalHessian (barrier A r c) x) =
      gaussian A c x * (A^2 * linear k u x (outer (x-c) (x-c)) -
        A * linear k u x (1 + symOuter (drift x) (x-c))) := by
  rw [sphericalHessian_eq,Hess_barrier,gradient_barrier]
  simp only [symOuter_smul_right,map_add,map_smul,map_sub,smul_eq_mul]
  ring

def SphericalBarrier (k : ℕ) (u : E n → ℝ) (C A r : ℝ) (c : E n) :=
  ∀ x : E n, r/2 ≤ ‖x-c‖ → ‖x-c‖ ≤ r →
    C * (barrier A r c x + gradientLength (barrier A r c) x) <
      linear k u x (sphericalHessian (barrier A r c) x)

theorem barrier_gradient (hA : 0 < A) (r : ℝ) (c x : E n) :
    gradientLength (barrier A r c) x = A * (gaussian A c x * rootNorm x (x-c)) := by
  rw [gradientLength,gradient_norm,gradient_barrier,rootNorm_scale,rootNorm_scale,abs_neg,
    abs_of_pos hA,abs_of_pos (gaussian_pos A c x)]

set_option maxHeartbeats 600000 in
theorem spherical_barrier_exists (h : RankEquation R k d f u) (hC : 0 ≤ C)
    (hr : 0 < r) (hs : closedBall c r ⊆ disk n R) :
    ∃ A : ℝ, 0 < A ∧ SphericalBarrier k u C A r c := by
  let S := closedBall c r ∩ {y | r/2 ≤ ‖y-c‖}
  have hS : IsCompact S := (isCompact_closedBall c r).inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have hl := h.linear_cont.mono (show S ⊆ disk n R from fun _ hy => hs hy.1)
  have ha : ContinuousOn (fun y => y-c) S := (continuous_id.sub continuous_const).continuousOn
  have ho : ContinuousOn (fun y => outer (y-c) (y-c)) S := fun y _ =>
    (cont_outer (continuousAt_id.sub continuousAt_const)
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  have hd : ContinuousOn (fun y => symOuter (drift y) (y-c)) S := fun y _ =>
    (cont_symOuter (drift_cd _).continuousAt
      (continuousAt_id.sub continuousAt_const)).continuousWithinAt
  have hg : ContinuousOn (fun y => rootNorm y (y-c)) S := by
    exact ((w_smooth.continuous.continuousOn.pow 2).mul
      ((ha.norm.pow 2).add ((continuousOn_id.inner (𝕜 := ℝ) ha).pow 2))).sqrt
  obtain ⟨b,hb,hb'⟩ := compact_positive hS (hl.clm_apply ho) (fun y hy =>
    h.linear_pos (hs hy.1) (norm_pos_iff.mp ((half_pos hr).trans_le hy.2)))
  obtain ⟨B,hB⟩ := hS.bddAbove_image (hl.clm_apply ((continuousOn_const (c := (1:Mat n))).add hd))
  obtain ⟨M,hM⟩ := hS.bddAbove_image hg
  obtain ⟨A,hA,he⟩ := barrier_parameter (B:=B) hb hC M
  refine ⟨A,hA,fun x hx hx' => ?_⟩
  have hm : x ∈ S := ⟨mem_closedBall.mpr (by rwa [dist_eq_norm]),hx⟩
  have hlower : b ≤ linear k u x (outer (x-c) (x-c)) := hb' _ hm
  have hupper : linear k u x (1 + symOuter (drift x) (x-c)) ≤ B := hB ⟨x,hm,rfl⟩
  have hv : rootNorm x (x-c) ≤ M := hM ⟨x,hm,rfl⟩
  have hp := gaussian_pos A c x
  rw [barrier_gradient hA,barrier_contraction]
  calc
    _ ≤ gaussian A c x * (C * (1+A*M)) := by
      unfold barrier
      have hh := mul_le_mul_of_nonneg_left hv (mul_pos hA hp).le
      linarith only [mul_le_mul_of_nonneg_left hh hC,
        mul_nonneg hC (Real.exp_pos (-A*(r^2/2))).le]
    _ < gaussian A c x * (A^2*b - A*B) := mul_lt_mul_of_pos_left he hp
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub
      (mul_le_mul_of_nonneg_left hlower (sq_nonneg _))
      (mul_le_mul_of_nonneg_left hupper hA.le)) hp.le

theorem SphericalBarrier.no_test {t m : ℝ} (hb : SphericalBarrier k u C A r c)
    (hC : 0 ≤ C) (ht : 0 < t) (hm : m ≤ 0) (hx : ‖x‖ < R)
    (h1 : r/2 ≤ ‖x-c‖) (h2 : ‖x-c‖ ≤ r)
    (h : SphericalViscosity R k u C)
    (hd : offset t m (barrier A r c) x = leastRadius u x ∧
      ∀ᶠ y in 𝓝 x, offset t m (barrier A r c) y ≤ leastRadius u y) : False := by
  have hc := barrier_cd A r c x
  have he : offset t m (barrier A r c) x + gradientLength (offset t m (barrier A r c)) x ≤
      t * (barrier A r c x + gradientLength (barrier A r c) x) := by
    rw [gradientLength,gradient_norm,offset_grad (cd2_diff hc),rootNorm_scale,abs_of_pos ht,
      gradientLength,gradient_norm]
    change t * barrier A r c x + m + _ ≤ _
    linarith only [hm]
  have hl := (h x hx _ (offset_cd hc _ _) hd.1 hd.2).trans (mul_le_mul_of_nonneg_left he hC)
  rw [sphericalHessian_eq,offset_Hess hc,offset_grad (cd2_diff hc),symOuter_smul_right,
    ← smul_add,← sphericalHessian_eq,map_smul,smul_eq_mul] at hl
  linarith only [hl,mul_lt_mul_of_pos_left (hb _ h1 h2) ht]

end RankEquation

end CapillaryLp
