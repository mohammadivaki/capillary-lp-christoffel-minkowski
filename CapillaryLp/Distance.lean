import PaperLib.Geometry.Convex.ParallelNormalSteiner
import PaperLib.Geometry.Convex.Polytope.NormalCone

/-! # The nearest point and the exterior normal of a convex set -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}


def foot (K : ConvexBody V) := nearestPointProj (K : Set V)
def gap (K : ConvexBody V) (x : V) := x - foot K x
def unit (v : V) := ‖v‖⁻¹ • v

omit [FiniteDimensional ℝ V] in
theorem norm_unit (hv : v ≠ 0) : ‖unit v‖ = 1 := by
  rw [unit, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

omit [FiniteDimensional ℝ V] in
theorem norm_smul_unit (v : V) : ‖v‖ • unit v = v := by
  by_cases hv : v = 0
  · simp [hv]
  exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hv) _

omit [FiniteDimensional ℝ V] in
theorem unit_smul (hr : 0 < r) (hu : ‖u‖ = 1) : unit (r • u) = u := by
  rw [unit,norm_smul,Real.norm_of_nonneg hr.le,hu,mul_one,inv_smul_smul₀ hr.ne']

theorem foot_mem (K : ConvexBody V) (x : V) : foot K x ∈ K :=
  (Convex.nearestPointProj_mem_and_inner_le_zero K.nonempty K.isCompact K.convex x).1

theorem gap_normal (hy : y ∈ K) (x : V) : ⟪gap K x,y - foot K x⟫ ≤ 0 :=
  (Convex.nearestPointProj_mem_and_inner_le_zero K.nonempty K.isCompact K.convex x).2 y hy

theorem gap_le (hy : y ∈ K) (x : V) : ‖gap K x‖ ≤ ‖x - y‖ :=
  Convex.norm_sub_nearestPointProj_le K.nonempty K.isCompact K.convex x hy

theorem gap_eq_zero : gap K x = 0 ↔ x ∈ K := by
  constructor
  · intro h
    exact (sub_eq_zero.mp h).symm ▸ foot_mem K x
  intro h
  exact norm_le_zero_iff.mp (by simpa using gap_le h x)

theorem gap_pos : 0 < ‖gap K x‖ ↔ x ∉ K := by rw [norm_pos_iff,Ne, gap_eq_zero]

theorem foot_cont (K : ConvexBody V) : Continuous (foot K) :=
  Convex.continuous_nearestPointProj K.nonempty K.isCompact K.convex

theorem gap_cont (K : ConvexBody V) : Continuous (gap K) := continuous_id.sub (foot_cont K)

omit [FiniteDimensional ℝ V] in
theorem unit_cont (hx : x ≠ 0) : ContinuousAt unit x :=
  (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id

theorem foot_support (K : ConvexBody V) (x : V) :
    foot K x ∈ Convex.supportFaceSet (K : Set V) (gap K x) := by
  refine ⟨foot_mem _ _,fun y hy => ?_⟩
  have hh := gap_normal hy x
  rw [inner_sub_right,sub_nonpos] at hh
  rw [real_inner_comm (gap K x) y,real_inner_comm (gap K x) (foot K x)]
  exact hh

theorem foot_add (hx : x ∈ Convex.supportFaceSet (K : Set V) v) : foot K (x+v) = x := by
  have hu : x + v ∈ unpSet (K : Set V) := by
    rw [unpSet_eq_univ_of_isClosed_convex K.nonempty K.isClosed K.convex]
    exact mem_univ _
  apply (eq_nearestPointProj_of_mem_unpSet hu _).symm
  refine (mem_metricProjSet_iff_inner_le_zero K.convex).mpr ⟨hx.1,fun y hy => ?_⟩
  rw [add_sub_cancel_left,inner_sub_right,real_inner_comm y v,real_inner_comm x v]
  exact sub_nonpos.mpr (hx.2 y hy)

theorem gap_add (hx : x ∈ Convex.supportFaceSet (K : Set V) v) : gap K (x+v) = v := by
  rw [gap,foot_add hx,add_sub_cancel_left]

end CapillaryLp.Steiner
