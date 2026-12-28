import CapillaryLp.Problem
import CapillaryLp.SupportBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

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

namespace GraphSegment

open MeasureTheory

variable {G : E n → E n} {v : E n} {a : ℝ}

/-- Integrate the derivative of `t ↦ f (x + t • v)` on a segment in the closed domain.
The chain rule gives the derivative within the interval, also at its endpoints. -/
theorem integral (hc : Convex ℝ Ω)
    (hd : ∀ z ∈ Ω, HasGradientWithinAt f (G z) Ω z)
    (hg : ∀ z ∈ Ω, ‖G z‖ ≤ R)
    (hx : x ∈ Ω) (ha : 0 < a) (hy : x + a • v ∈ Ω) :
    (f (x + a • v) - f x = ∫ t in (0:ℝ)..a, ⟪G (x + t • v), v⟫) ∧
    (∫ t in (0:ℝ)..a, |⟪G (x + t • v), v⟫|) ≤ a * (R * ‖v‖) := by
  let L : ℝ → E n := fun t => x + t • v
  let γ := f ∘ L
  let d : ℝ → ℝ := fun t => ⟪G (L t),v⟫
  have hm : MapsTo L (Icc 0 a) Ω := by
    intro t ht
    have h := hc.add_smul_sub_mem hx hy
      (show t / a ∈ Icc (0:ℝ) 1 from ⟨div_nonneg ht.1 ha.le, (div_le_one ha).mpr ht.2⟩)
    rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ha.ne'] at h
  have hw (t : ℝ) (ht : t ∈ Icc 0 a) : HasDerivWithinAt γ (d t) (Icc 0 a) t := by
    have h := (hd _ (hm ht)).hasFDerivWithinAt.comp_hasDerivWithinAt t
      (line_deriv x v t).hasDerivWithinAt hm
    rw [InnerProductSpace.toDual_apply_apply] at h
    exact h
  have hh (t : ℝ) (ht : t ∈ Ioo 0 a) : HasDerivAt γ (d t) t :=
    (hw t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hb (t : ℝ) (ht : t ∈ Icc 0 a) : ‖d t‖ ≤ R * ‖v‖ :=
    (norm_inner_le_norm (G (L t)) v).trans
      (mul_le_mul_of_nonneg_right (hg _ (hm ht)) (norm_nonneg v))
  have hi : IntervalIntegrable d volume 0 a := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
    have h : IntegrableOn (deriv γ) (Ioo 0 a) := by
      refine Integrable.mono' (integrableOn_const (C := R * ‖v‖) (by simp))
        (measurable_deriv γ).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [(hh t ht).deriv]
      exact hb t (Ioo_subset_Icc_self ht)
    exact h.congr_fun (fun t ht => (hh t ht).deriv) measurableSet_Ioo
  constructor
  · have hcont : ContinuousOn γ (Icc 0 a) := fun t ht => (hw t ht).continuousWithinAt
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hcont hh hi
    simpa only [γ, Function.comp_apply, L, zero_smul, add_zero] using h.symm
  · have h := intervalIntegral.integral_mono_on ha.le hi.norm
      (intervalIntegrable_const (c := R * ‖v‖)) hb
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact h

/-- The bound on a segment follows by integrating the absolute value of the derivative. -/
theorem abs_sub (hc : Convex ℝ Ω)
    (hd : ∀ z ∈ Ω, HasGradientWithinAt f (G z) Ω z)
    (hg : ∀ z ∈ Ω, ‖G z‖ ≤ R)
    (hx : x ∈ Ω) (ha : 0 < a) (hy : x + a • v ∈ Ω) :
    |f (x + a • v) - f x| ≤ a * (R * ‖v‖) := by
  obtain ⟨he,hb⟩ := integral hc hd hg hx ha hy
  rw [he, ← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_integral_norm ha.le).trans hb

/-- Integrate from a nearest boundary point `y` to `x` in the unit direction
`(x-y)/‖x-y‖`, as in the proof of Theorem 2.9. -/
theorem dist_bound (hk : IsCompact Ω) (hc : Convex ℝ Ω)
    (hd : ∀ z ∈ Ω, HasGradientWithinAt f (G z) Ω z)
    (hg : ∀ z ∈ Ω, ‖G z‖ ≤ R)
    (hb : ∀ z ∈ frontier Ω, f z = 0)
    (hne : (frontier Ω).Nonempty) (hx : x ∈ Ω) :
    |f x| ≤ infDist x (frontier Ω) * R := by
  obtain ⟨y,hy,he⟩ := isClosed_frontier.exists_infDist_eq_dist hne x
  rw [he, dist_eq_norm]
  by_cases h : x = y
  · simp [h, hb y hy]
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  let ξ := ‖x-y‖⁻¹ • (x-y)
  have hξ : ‖ξ‖ = 1 := by
    rw [show ξ = ‖x-y‖⁻¹ • (x-y) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hend : y + ‖x-y‖ • ξ = x := by
    unfold ξ
    rw [smul_inv_smul₀ hp.ne', add_sub_cancel]
  have ha := abs_sub (v := ξ) hc hd hg (hk.isClosed.frontier_subset hy) hp (hend.symm ▸ hx)
  rwa [hend, hb y hy, sub_zero, hξ, mul_one] at ha

/-- The estimate at the origin gives the inscribed disk. -/
theorem disk_subset (hk : IsCompact Ω) (hc : Convex ℝ Ω)
    (hd : ∀ z ∈ Ω, HasGradientWithinAt f (G z) Ω z)
    (hg : ∀ z ∈ Ω, ‖G z‖ ≤ R)
    (hb : ∀ z ∈ frontier Ω, f z = 0) (hR : 0 < R) (hz : 0 ∈ Ω) :
    disk n (-f 0 / R) ⊆ Ω := by
  intro x hx
  by_cases hx' : x = 0
  · rwa [hx']
  obtain ⟨t,ht,htx⟩ := ray_frontier hk hz hx'
  rw [zero_add] at htx
  have h := dist_bound hk hc hd hg hb ⟨_,htx⟩ hz
  have hi := (le_div_iff₀ hR).mp (mem_disk.mp hx)
  have hle : ‖x‖ * R ≤ dist (0 : E n) (t • x) * R :=
    hi.trans ((neg_le_abs _).trans (h.trans
      (mul_le_mul_of_nonneg_right (infDist_le_dist_of_mem htx) hR.le)))
  rw [dist_zero_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht] at hle
  have ht' : 1 ≤ t := by
    apply le_of_mul_le_mul_right _ (mul_pos (norm_pos_iff.mpr hx') hR)
    rwa [one_mul, ← mul_assoc]
  have hp := zero_lt_one.trans_le ht'
  have H := hc hz (hk.isClosed.frontier_subset htx)
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ ht')) (inv_pos.mpr hp).le (sub_add_cancel _ _)
  simpa [inv_smul_smul₀ hp.ne'] using H

/-- Integrating from the origin along `t ↦ t • x` gives the lateral cone bound. -/
theorem radial (hc : Convex ℝ Ω)
    (hd : ∀ z ∈ Ω, HasGradientWithinAt f (G z) Ω z)
    (hg : ∀ z ∈ Ω, ‖G z‖ ≤ R) (hz : 0 ∈ Ω) (hx : x ∈ Ω) :
    f x - f 0 ≤ ‖x‖ * R := by
  have ha := abs_sub (v := x) hc hd hg hz zero_lt_one (by simpa using hx)
  rw [one_smul,zero_add,one_mul,mul_comm R] at ha
  exact (le_abs_self _).trans ha

end GraphSegment

theorem CapillaryGraph.bound (hf : CapillaryGraph θ Ω f) (hθ : Acute θ)
    (hx : x ∈ Ω) (hy : y ∈ Ω) : f y - f x ≤ Real.tan θ * dist x y := by
  have he : x + (1:ℝ) • (y-x) = y := by module
  have ha := GraphSegment.abs_sub (G := gradient f) (v := y-x) hf.convex.1
    (fun z hz => (hf.diff z hz).hasGradientAt.hasFDerivAt.hasFDerivWithinAt)
    (fun _ hz => hf.grad hθ hz) hx zero_lt_one (by rwa [he])
  rw [he, one_mul, ← dist_eq_norm, dist_comm y] at ha
  exact (le_abs_self _).trans ha

theorem CapillaryGraph.dist_bound (hf : CapillaryGraph θ Ω f) (hθ : Acute θ)
    (hn : 0 < n) (hx : x ∈ Ω) : |f x| ≤ infDist x (frontier Ω) * Real.tan θ := by
  have he : e (n := n) ⟨0,hn⟩ ≠ 0 := by simp [e]
  obtain ⟨_,_,hb⟩ := ray_frontier hf.compact hx he
  exact GraphSegment.dist_bound (G := gradient f) hf.compact hf.convex.1
    (fun z hz => (hf.diff z hz).hasGradientAt.hasFDerivAt.hasFDerivWithinAt)
    (fun _ hz => hf.grad hθ hz) hf.boundary ⟨_,hb⟩ hx

end CapillaryLp
