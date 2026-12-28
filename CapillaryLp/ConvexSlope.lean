import CapillaryLp.Cone

/-! # The estimates for a convex graph with derivatives taken within its domain -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}


theorem graph_subgradient (hc : ConvexOn ℝ Ω f) (hd : DifferentiableWithinAt ℝ f Ω x)
    (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ⟪gradientWithin f Ω x,y-x⟫ ≤ f y - f x := by
  let L : ℝ → E n := fun t => x + t • (y-x)
  have he : L 0 = x := by simp [L]
  have hl : HasFDerivWithinAt f (fderivWithin ℝ f Ω x) Ω (L 0) := by
    rw [he]; exact hd.hasFDerivWithinAt
  have hm : MapsTo L (Ioc (0:ℝ) 1) Ω :=
    fun t ht => hc.1.add_smul_sub_mem hx hy ⟨ht.1.le,ht.2⟩
  have hh := hl.comp_hasDerivWithinAt 0 (line_deriv x (y-x) 0).hasDerivWithinAt hm
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp),nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at hh
  rw [inner_gradientWithin_left]
  refine le_of_tendsto hh ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds zero_lt_one)] with t ht ht'
  change 0 < t at ht
  change t < 1 at ht'
  have hb := hc.2 hx hy (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel _ _)
  rw [show (1-t) • x + t • y = x + t • (y-x) by module,smul_eq_mul,smul_eq_mul] at hb
  rw [slope_def_field,sub_zero,div_le_iff₀ ht,Function.comp_apply,Function.comp_apply,he]
  dsimp only [L]
  linarith

structure GraphSlope (R : ℝ) (Ω : Set (E n)) (f : E n → ℝ) : Prop where
  compact : IsCompact Ω
  convex : ConvexOn ℝ Ω f
  diff : DifferentiableOn ℝ f Ω
  nonpos : ∀ x ∈ Ω, f x ≤ 0
  boundary : ∀ x ∈ frontier Ω, f x = 0
  rim : ∀ x ∈ frontier Ω, ‖gradientWithin f Ω x‖ = R

namespace GraphSlope

theorem grad (hf : GraphSlope R Ω f) (hR : 0 < R) (hx : x ∈ Ω) :
    ‖gradientWithin f Ω x‖ ≤ R := by
  by_cases ha : gradientWithin f Ω x = 0
  · rw [ha,norm_zero]; exact hR.le
  obtain ⟨t,ht,hb⟩ := ray_frontier hf.compact hx ha
  rcases ht.eq_or_lt with he|ht'
  · subst t
    simp at hb
    exact (hf.rim _ hb).le
  have hy := hf.compact.isClosed.frontier_subset hb
  have h1 := graph_subgradient hf.convex (hf.diff _ hx) hx hy
  have h2 := graph_subgradient hf.convex (hf.diff _ hy) hy hx
  rw [add_sub_cancel_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at h1
  rw [← neg_sub,add_sub_cancel_left,inner_neg_right,real_inner_smul_right] at h2
  have h3 := real_inner_le_norm (gradientWithin f Ω (x+t • gradientWithin f Ω x))
    (gradientWithin f Ω x)
  rw [hf.rim _ hb] at h3
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr ha)
  exact (le_of_mul_le_mul_left (by nlinarith only [h1,h2]) ht').trans h3

theorem bound (hf : GraphSlope R Ω f) (hR : 0 < R) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    f y - f x ≤ R * dist x y := by
  have ht := graph_subgradient hf.convex (hf.diff _ hy) hy hx
  have hl := (abs_le.mp (xy_estimate (gradientWithin f Ω y) (x-y))).1
  rw [dist_eq_norm]
  exact (show f y - f x ≤ ‖gradientWithin f Ω y‖ * ‖x-y‖ by linarith).trans
    (mul_le_mul_of_nonneg_right (hf.grad hR hy) (norm_nonneg _))

theorem dist_bound (hf : GraphSlope R Ω f) (hR : 0 < R) (hn : 0 < n) (hx : x ∈ Ω) :
    |f x| ≤ infDist x (frontier Ω) * R := by
  have he : e (n := n) ⟨0,hn⟩ ≠ 0 := by simp [e]
  obtain ⟨_,_,hb⟩ := ray_frontier hf.compact hx he
  rw [abs_of_nonpos (hf.nonpos _ hx),← div_le_iff₀ hR,le_infDist ⟨_,hb⟩]
  intro y hy
  have h := hf.bound hR hx (hf.compact.isClosed.frontier_subset hy)
  rw [hf.boundary _ hy,zero_sub,mul_comm] at h
  exact (div_le_iff₀ hR).mpr h

theorem disk_subset (hf : GraphSlope R Ω f) (hR : 0 < R) (hz : 0 ∈ Ω) :
    disk n (-f 0 / R) ⊆ Ω := by
  intro x hx
  by_cases hx' : x = 0
  · rwa [hx']
  obtain ⟨t,ht,hb⟩ := ray_frontier hf.compact hz hx'
  rw [zero_add] at hb
  have hy := hf.compact.isClosed.frontier_subset hb
  have h := hf.bound hR hz hy
  rw [hf.boundary _ hb,zero_sub,dist_zero_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at h
  have hi := (le_div_iff₀ hR).mp (mem_disk.mp hx)
  have ht' : 1 ≤ t := by
    apply le_of_mul_le_mul_right _ (mul_pos (norm_pos_iff.mpr hx') hR)
    linarith
  have hp := zero_lt_one.trans_le ht'
  have hg := hf.convex.1 hz hy (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht'))
    (inv_pos.mpr hp).le (sub_add_cancel _ _)
  simpa [inv_smul_smul₀ hp.ne'] using hg

theorem cone_subset (hf : GraphSlope R Ω f) (hR : 0 < R) (hz : 0 ∈ Ω) :
    graphCone n R (-f 0) ⊆ underGraph Ω f := by
  rintro z ⟨hz₁,hz₂⟩
  have hy := hf.disk_subset hR hz (mem_disk.mpr
    ((le_div_iff₀ hR).mpr ((le_add_of_nonneg_right hz₁).trans hz₂)))
  have hb := hf.bound hR hz hy
  rw [dist_zero_left] at hb
  exact ⟨hy,hz₁,by linarith⟩

end GraphSlope


end CapillaryLp

