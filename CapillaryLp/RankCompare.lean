import CapillaryLp.RankQuotient
import CapillaryLp.RankShift

/-! # Comparison of the least radius with the exponential barrier -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {c a b : E n} {r A C : ℝ} {k : ℕ} {d : ℝ} {f ψ : E n → ℝ}

theorem quotient_lower {s : ℝ} (h : ∀ a : E n, ‖a‖ = 1 → s ≤ radiusQuotient u (x,a))
    (b : E n) : s * D2 w x b b ≤ D2 u x b b := by
  by_cases hb : b = 0
  · simp [hb]
  have hl := h (‖b‖⁻¹ • b) (by simp [hb])
  have he := (le_div_iff₀ (D2_w_pos x (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hb)) hb))).mp hl
  simp at he
  have hp := norm_pos_iff.mpr hb
  field_simp at he
  exact he

def gap (t : ℝ) (u v : E n → ℝ) (p : E n × E n) := radiusQuotient u p - t * v p.1

theorem lowerTest_of_min {t : ℝ} (hv : ContDiffAt ℝ 2 v x) (hp : PosAt u x)
    (hx : ‖x-c‖ < r) (ha : ‖a‖ = 1)
    (hm : IsMinOn (gap t u v) (closedBall c r ×ˢ sphere (0:E n) 1) (x,a)) :
    LowerTest u (offset t (gap t u v (x,a)) v) x a := by
  have he : offset t (gap t u v (x,a)) v x = radiusQuotient u (x,a) := by
    change t * v x + (radiusQuotient u (x,a) - t * v x) = _
    ring
  refine ⟨offset_cd hv _ _,he.symm ▸ hp.quotient_pos ha,ha,?_,?_⟩
  · rw [he,radiusQuotient,div_mul_cancel₀ _ (D2_w_pos x (unit_ne ha)).ne']
  · filter_upwards [closedBall_mem_nhds_of_mem (show x ∈ ball c r by
      rwa [mem_ball,dist_eq_norm])] with y hy
    refine quotient_lower ?_
    intro b hb
    have hl := @hm (y,b) ⟨hy,mem_sphere_zero_iff_norm.mpr hb⟩
    change t * v y + gap t u v (x,a) ≤ radiusQuotient u (y,b)
    exact (le_sub_iff_add_le'.mp hl)

theorem RankEquation.compare_barrier (h : RankEquation R k d f u)
    (hr : 0 < r) (hs : ‖c‖ + r ≤ R)
    (hp : ∀ x : E n, ‖x-c‖ < r → PosAt u x) :
    ∃ A t : ℝ, 0 < A ∧ 0 < t ∧ ∀ x ∈ closedBall c r, ∀ b : E n,
      t * barrier A r c x * D2 w x b b ≤ D2 u x b b := by
  have hc := h.reg.c3.c2
  obtain ⟨C,hC,hb⟩ := h.test_bound
  obtain ⟨A,hA,hB⟩ := h.barrier_exists hC hr (ball_subset_disk hs)
  obtain ⟨t,ht,hi,hg⟩ := barrier_factor hc hA hr hs hp
  refine ⟨A,t,hA,ht,?_⟩
  intro y hy
  apply quotient_lower
  intro b hb'
  let S := closedBall c r ×ˢ sphere (0:E n) 1
  let v := barrier A r c
  have hS : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_sphere _ _)
  have hc' : ContinuousOn (gap t u v) S :=
    (hc.quotient_cont (ball_subset_disk hs)).sub
      (continuousOn_const.mul (fun p _ =>
        ((barrier_cd A r c p.1).continuousAt.comp continuousAt_fst).continuousWithinAt))
  have hyb : (y,b) ∈ S := ⟨hy,mem_sphere_zero_iff_norm.mpr hb'⟩
  obtain ⟨⟨x,a⟩,hx,hm⟩ := hS.exists_isMinOn ⟨_,hyb⟩ hc'
  apply sub_nonneg.mp
  refine le_trans ?_ (hm hyb)
  apply sub_nonneg.mpr
  have hx' : ‖x-c‖ ≤ r := by simpa [mem_closedBall,dist_eq_norm] using hx.1
  have ha : ‖a‖ = 1 := mem_sphere_zero_iff_norm.mp hx.2
  rcases hx'.eq_or_lt with he|hl
  · change t * barrier A r c x ≤ D2 u x a a / D2 w x a a
    rw [barrier_zero A he,mul_zero]
    exact div_nonneg (h.convex.nn _ (ball_subset_disk hs hx.1) _) (D2_w_pos _ (unit_ne ha)).le
  rcases le_total ‖x-c‖ (r/2) with h1|h1
  · exact hi _ h1 a ha
  have hd := lowerTest_of_min (barrier_cd A r c x) (hp x hl) hl ha hm
  have hxR := (shift_norm x c).trans_lt ((add_lt_add_right hl _).trans_le hs)
  by_contra! hneg
  exact hB.no_test hC ht (sub_nonpos.mpr hneg.le) hxR h1 hx' (hg x hx.1) hb hd


end CapillaryLp

