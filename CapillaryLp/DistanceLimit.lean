import CapillaryLp.Distance

/-! # Continuity of the nearest point under Hausdorff convergence -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {ι : Type} {𝓕 : Filter ι} {A : ι → ConvexBody V}


theorem gap_dist (K : ConvexBody V) (x : V) : ‖gap K x‖ = infDist x (K : Set V) := by
  rw [gap,← dist_eq_norm]
  exact dist_nearestPointProj_of_mem_unpSet (by
    rw [unpSet_eq_univ_of_isClosed_convex K.nonempty K.isClosed K.convex]
    exact mem_univ _)

theorem gap_of_mem (K : ConvexBody V) (hx : x ∈ P) : ‖gap K x‖ ≤ dist P K := by
  rw [gap_dist,← P.hausdorffDist_coe]
  exact infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top

theorem gap_change (P K : ConvexBody V) (x : V) :
    |‖gap P x‖ - ‖gap K x‖| ≤ dist P K := by
  rw [gap_dist,gap_dist,← P.hausdorffDist_coe]
  exact abs_infDist_sub_infDist_le_hausdorffDist ConvexBody.hausdorffEDist_ne_top _

theorem gap_angle (K : ConvexBody V) (hy : y ∈ P) (x : V) :
    ⟪gap K x,y - foot K x⟫ ≤ ‖gap K x‖ * dist P K := by
  have hh := real_inner_le_norm (gap K x) (gap K y)
  have he := hh.trans (mul_le_mul_of_nonneg_left (gap_of_mem K hy) (norm_nonneg _))
  rw [show y - foot K x = gap K y + (foot K y - foot K x) by unfold gap; abel,inner_add_right]
  exact add_le_of_le_of_nonpos he (gap_normal (foot_mem _ _) _)

theorem gap_difference (P K : ConvexBody V) (x : V) :
    ‖gap P x - gap K x‖ ^ 2 ≤ (‖gap P x‖ + ‖gap K x‖) * dist P K := by
  have hh := gap_angle P (foot_mem K x) x
  rw [dist_comm K P] at hh
  have he := gap_angle K (foot_mem P x) x
  rw [← real_inner_self_eq_norm_sq,inner_sub_left,
    show gap P x - gap K x = foot K x - foot P x by unfold gap; abel,add_mul]
  rw [← neg_sub (foot K x),inner_neg_right] at he
  linarith only [hh,he]

theorem gap_tendsto (hA : Tendsto A 𝓕 (𝓝 K)) (x : V) :
    Tendsto (fun i => gap (A i) x) 𝓕 (𝓝 (gap K x)) := by
  have hd := tendsto_iff_dist_tendsto_zero.mp hA
  have hn : Tendsto (fun i => ‖gap (A i) x‖) 𝓕 (𝓝 ‖gap K x‖) := by
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ hd)
    exact fun i => by rw [Real.dist_eq]; exact gap_change _ _ _
  have hs := ((hn.add (tendsto_const_nhds (x:=‖gap K x‖))).mul hd).sqrt
  rw [mul_zero,Real.sqrt_zero] at hs
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hs)
  intro i
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (gap_difference (A i) K x)

end CapillaryLp.Steiner
