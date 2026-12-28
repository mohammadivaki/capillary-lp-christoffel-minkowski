import CapillaryLp.DistanceLimit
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

theorem positive_span (hk : symmetric K) (hl : L = Submodule.span ℝ (K : Set V)) :
    ∃ c > 0, ∀ ξ : L, ‖ξ‖ = 1 → 2*c ≤ K.innerSupportFun ξ := by
  have hc : Continuous (fun ξ : L => K.innerSupportFun ξ) :=
    K.lipschitzWith_innerSupportFun.continuous.comp continuous_subtypeVal
  rcases (sphere (0:L) 1).eq_empty_or_nonempty with h|h
  · exact ⟨1,one_pos,fun ξ hξ =>
      (notMem_empty ξ (h ▸ mem_sphere_zero_iff_norm.mpr hξ)).elim⟩
  obtain ⟨η,hη,he⟩ := (isCompact_sphere (0:L) 1).exists_isMinOn h hc.continuousOn
  have hd := support_pos hk (hl ▸ η.2) (mem_sphere_zero_iff_norm.mp hη)
  refine ⟨_,half_pos hd,fun ξ hξ => ?_⟩
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact he (mem_sphere_zero_iff_norm.mpr hξ)

end CapillaryLp.Steiner
