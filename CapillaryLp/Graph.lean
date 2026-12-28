import CapillaryLp.Problem
import CapillaryLp.SupportBounds

/-! # Convex graphs and their boundary angle -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {Ω : Set (E n)} {f : E n → ℝ} {θ : ℝ}

theorem ray_frontier (hc : IsCompact Ω) (hx : x ∈ Ω) {a : E n} (ha : a ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ x+t • a ∈ frontier Ω := by
  let S := {t : ℝ | x + t • a ∈ Ω}
  have hz : (0:ℝ) ∈ S := by simpa [S]
  have hs : IsClosed S := hc.isClosed.preimage (by fun_prop : Continuous (fun t : ℝ => x+t • a))
  have hb : BddAbove S := by
    obtain ⟨C,hC⟩ := hc.isBounded.exists_norm_le
    refine ⟨(C + ‖x‖) / ‖a‖,fun t ht => ?_⟩
    have h := norm_sub_le (x+t • a) x
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs] at h
    exact (le_div_iff₀ (norm_pos_iff.mpr ha)).mpr
      ((mul_le_mul_of_nonneg_right (le_abs_self t) (norm_nonneg _)).trans
        (h.trans (add_le_add (hC _ ht) le_rfl)))
  refine ⟨sSup S,le_csSup hb hz,subset_closure (hs.csSup_mem ⟨_,hz⟩ hb),?_⟩
  intro hi
  have he : ∀ᶠ t : ℝ in 𝓝[>] (sSup S), x+t • a ∈ Ω :=
    ((show Continuous (fun t : ℝ => x+t • a) by fun_prop).continuousWithinAt.tendsto)
      (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨t,ht,ht'⟩ := (he.and self_mem_nhdsWithin).exists
  exact (le_csSup hb (show t ∈ S from ht)).not_gt ht'

theorem convex_graph_tangent (hf : ConvexOn ℝ Ω f) (hd : DifferentiableAt ℝ f x)
    (hx : x ∈ Ω) (hy : y ∈ Ω) : ⟪gradient f x,y-x⟫ ≤ f y - f x := by
  have hl := (hasDerivAt_id' (0:ℝ)).mul_const (f y - f x)
  have he := (hl.sub (fderiv_line hd (y-x)))
  have ht := along_nonneg he (by
    intro t ht
    have h := hf.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    rw [show (1-t) • x + t • y = x + t • (y-x) by module,smul_eq_mul,smul_eq_mul] at h
    simp only [Pi.sub_apply,zero_smul,add_zero,zero_mul]
    linarith)
  rw [inner_gradient_left]
  linarith

/-- The upward unit normal of the lower graph is (−Df,1)/w(Df). -/
structure CapillaryGraph (θ : ℝ) (Ω : Set (E n)) (f : E n → ℝ) : Prop where
  compact : IsCompact Ω
  convex : ConvexOn ℝ Ω f
  diff : ∀ x ∈ Ω, DifferentiableAt ℝ f x
  nonpos : ∀ x ∈ Ω, f x ≤ 0
  boundary : ∀ x ∈ frontier Ω, f x = 0
  angle : ∀ x ∈ frontier Ω, (normal (-gradient f x)).2 = Real.cos θ

theorem CapillaryGraph.rim_grad (hf : CapillaryGraph θ Ω f) (hθ : Acute θ)
    (hx : x ∈ frontier Ω) : ‖gradient f x‖ = Real.tan θ := by
  have h := hf.angle x hx
  change (w (-gradient f x))⁻¹ = Real.cos θ at h
  rw [← Real.inv_sqrt_one_add_tan_sq hθ.cos_pos,inv_inj] at h
  have he := w_sq (-gradient f x)
  rw [h,Real.sq_sqrt (by positivity),norm_neg] at he
  nlinarith [norm_nonneg (gradient f x),hθ.tan_pos]

theorem CapillaryGraph.grad (hf : CapillaryGraph θ Ω f) (hθ : Acute θ)
    (hx : x ∈ Ω) : ‖gradient f x‖ ≤ Real.tan θ := by
  by_cases ha : gradient f x = 0
  · rw [ha,norm_zero]; exact hθ.tan_pos.le
  obtain ⟨t,ht,hb⟩ := ray_frontier hf.compact hx ha
  rcases ht.eq_or_lt with he|ht'
  · subst t
    simp at hb
    exact (hf.rim_grad hθ hb).le
  have hy := hf.compact.isClosed.frontier_subset hb
  have h1 := convex_graph_tangent hf.convex (hf.diff _ hx) hx hy
  have h2 := convex_graph_tangent hf.convex (hf.diff _ hy) hy hx
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at h1
  rw [← neg_sub,add_sub_cancel_left,inner_neg_right,real_inner_smul_right] at h2
  have h3 := real_inner_le_norm (gradient f (x+t • gradient f x)) (gradient f x)
  rw [hf.rim_grad hθ hb] at h3
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr ha)
  exact (le_of_mul_le_mul_left (by nlinarith only [h1,h2]) ht').trans h3

theorem CapillaryGraph.bound (hf : CapillaryGraph θ Ω f) (hθ : Acute θ)
    (hx : x ∈ Ω) (hy : y ∈ Ω) : f y - f x ≤ Real.tan θ * dist x y := by
  have ht := convex_graph_tangent hf.convex (hf.diff _ hy) hy hx
  have hl := (abs_le.mp (xy_estimate (gradient f y) (x-y))).1
  rw [dist_eq_norm]
  exact (show f y - f x ≤ ‖gradient f y‖ * ‖x-y‖ by linarith).trans
    (mul_le_mul_of_nonneg_right (hf.grad hθ hy) (norm_nonneg _))

theorem CapillaryGraph.dist_bound (hf : CapillaryGraph θ Ω f) (hθ : Acute θ)
    (hn : 0 < n) (hx : x ∈ Ω) : |f x| ≤ infDist x (frontier Ω) * Real.tan θ := by
  have he : e (n := n) ⟨0,hn⟩ ≠ 0 := by simp [e]
  obtain ⟨_,_,hb⟩ := ray_frontier hf.compact hx he
  rw [abs_of_nonpos (hf.nonpos _ hx),← div_le_iff₀ hθ.tan_pos,le_infDist ⟨_,hb⟩]
  intro y hy
  have h := hf.bound hθ hx (hf.compact.isClosed.frontier_subset hy)
  rw [hf.boundary _ hy,zero_sub,mul_comm] at h
  exact (div_le_iff₀ hθ.tan_pos).mpr h


end CapillaryLp

