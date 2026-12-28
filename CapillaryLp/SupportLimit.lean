import CapillaryLp.DistanceLimit
import CapillaryLp.SubspaceBody
import PaperLib.Geometry.Convex.SteinerPoint

/-! # A positive support bound in the span of a Hausdorff limit -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}

open Real

variable {a b θ : ℝ} {U : Set L} {D : Set Lᗮ} {I : Set ℝ}

variable {z : Lᗮ} {δ : ℝ} {A : ℕ → ConvexBody V}


def symmetric (K : ConvexBody V) := ∀ x ∈ K, -x ∈ K

theorem symmetric_limit (hA : Tendsto A atTop (𝓝 K)) (ha : ∀ i, symmetric (A i)) :
    symmetric K := by
  intro x hx
  have hh : Tendsto (fun i => foot (A i) x) atTop (𝓝 x) := by
    have hg := tendsto_const_nhds (x:=x) |>.sub (gap_tendsto hA x)
    rw [gap_eq_zero.mpr hx,sub_zero] at hg
    simpa [gap] using hg
  have he : Tendsto (fun i => ‖gap K (-foot (A i) x)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _)
      (fun i => gap_of_mem K (ha i _ (foot_mem _ _))) (tendsto_iff_dist_tendsto_zero.mp hA)
  exact gap_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique
    (((gap_cont K).tendsto (-x)).comp hh.neg).norm he))

omit [FiniteDimensional ℝ V] in
theorem support_pos (hk : symmetric K) (hx : x ∈ Submodule.span ℝ (K : Set V))
    (hn : ‖x‖ = 1) : 0 < K.innerSupportFun x := by
  by_contra! h
  have he : Submodule.span ℝ (K : Set V) ≤ (innerSL ℝ x).ker := by
    apply Submodule.span_le.mpr
    intro y hy
    change ⟪x,y⟫ = 0
    rw [real_inner_comm]
    have hy' := (ConvexBody.inner_le_innerSupportFun x (hk y hy)).trans h
    rw [inner_neg_left] at hy'
    exact le_antisymm ((ConvexBody.inner_le_innerSupportFun x hy).trans h) (neg_nonpos.mp hy')
  have hz : ⟪x,x⟫ = 0 := he hx
  simp [hn] at hz

theorem interior_in_span (hs : symmetric K) (hl : L = Submodule.span ℝ (K : Set V))
    (hH : ambient H = K) : (interior (H : Set L)).Nonempty := by
  obtain ⟨x,hx⟩ := K.nonempty
  have hz : (0:V) ∈ (K : Set V) := by
    simpa only [midpoint_self_neg] using K.convex.midpoint_mem hx (hs _ hx)
  have hz' : (0:L) ∈ (H : Set L) := by
    apply (ambient_mem _ _).mp
    rw [hH]
    exact hz
  rw [H.convex.interior_nonempty_iff_affineSpan_eq_top,
    AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ L L H.nonempty,
    vectorSpan_eq_span_vsub_set_right ℝ hz']
  simp only [vsub_eq_sub,sub_zero,image_id']
  apply Submodule.map_injective_of_injective L.subtype_injective
  rw [Submodule.map_span,Submodule.map_top,L.range_subtype]
  change Submodule.span ℝ ((ambient H : ConvexBody V) : Set V) = L
  rw [hH,← hl]

theorem positive_span (hk : symmetric K) (hl : L = Submodule.span ℝ (K : Set V)) :
    ∃ c > 0, ∀ ξ : L, ‖ξ‖ = 1 → 2*c ≤ K.innerSupportFun ξ := by
  have hs : (K : Set V) ⊆ L := by rw [hl]; exact Submodule.subset_span
  obtain ⟨H,hH⟩ := subspace_rep hs
  obtain ⟨y,hy⟩ := interior_in_span hk hl hH
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have he (x : L) (hx : x ∈ H) : (x:V) ∈ K := hH ▸ (ambient_mem H x).mpr hx
  refine ⟨r/8,by positivity,fun ξ hξ => ?_⟩
  have hu : y + (r/2) • ξ ∈ H := by
    apply hb
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg
      (half_pos hr).le,hξ,mul_one]
    exact half_lt_self hr
  have ha := ConvexBody.inner_le_innerSupportFun (ξ:V) (he _ hu)
  have hc := ConvexBody.inner_le_innerSupportFun (ξ:V) (hk _ (he y (interior_subset hy)))
  change ⟪(y:V)+(r/2) • (ξ:V),(ξ:V)⟫ ≤ K.innerSupportFun ξ at ha
  rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    show ‖(ξ:V)‖ = 1 from hξ,one_pow,mul_one] at ha
  rw [inner_neg_left] at hc
  linarith only [ha,hc]

end CapillaryLp.Steiner
