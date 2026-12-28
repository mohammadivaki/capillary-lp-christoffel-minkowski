import CapillaryLp.DistanceLimit
import CapillaryLp.Tube
import Mathlib.Analysis.Convex.Measure

/-! # Almost everywhere convergence of the outer layers -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {ι : Type} {𝓕 : Filter ι} {A : ι → ConvexBody V}


theorem mem_of_close (hr : 0 < r) (hx : closedBall x r ⊆ (K : Set V))
    (h : dist K P < r) : x ∈ P := by
  by_contra ht
  have hh := gap_pos.mpr ht
  have hu := norm_unit (norm_pos_iff.mp hh)
  have hy : x + r • unit (gap P x) ∈ K := hx (by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,hu,mul_one])
  have he := gap_angle P hy x
  rw [add_sub_right_comm,inner_add_right,real_inner_smul_right,
    show x - foot P x = gap P x from rfl,real_inner_self_eq_norm_sq,
    unit,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hh.ne'] at he
  nlinarith only [he,mul_lt_mul_of_pos_left h hh,sq_nonneg ‖gap P x‖]

theorem eventual_interior (hA : Tendsto A 𝓕 (𝓝 K)) (hx : x ∈ interior (K : Set V)) :
    ∀ᶠ i in 𝓕, x ∈ A i := by
  obtain ⟨r,hr,hx'⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  filter_upwards [hA.eventually (ball_mem_nhds K hr)] with i hi
  exact mem_of_close hr hx' (by rw [dist_comm]; exact hi)

theorem gap_level_frontier (hr : 0 < r) (hx : ‖gap K x‖ = r) :
    x ∈ frontier (thickening r (K : Set V)) := by
  refine ⟨?_,fun hi => ?_⟩
  · have hb : ball (foot K x) r ⊆ thickening r (K : Set V) :=
      fun _ hy => mem_thickening_iff.mpr ⟨_,foot_mem _ _,hy⟩
    apply closure_mono hb
    rw [closure_ball _ hr.ne',mem_closedBall,dist_eq_norm]
    exact hx.le
  obtain ⟨y,hy,hy'⟩ := mem_thickening_iff.mp (interior_subset hi)
  rw [dist_eq_norm] at hy'
  exact (not_lt.mpr hx.ge) ((gap_le hy x).trans_lt hy')

theorem layer_tendsto (hA : Tendsto A 𝓕 (𝓝 K)) (hr : 0 < r)
    (hx : x ∉ frontier (K : Set V)) (hy : x ∉ frontier (thickening r (K : Set V))) :
    ∀ᶠ i in 𝓕, (x ∈ layer (A i) r ↔ x ∈ layer K r) := by
  by_cases hh : x ∈ K
  · have hi : x ∈ interior (K : Set V) := by
      by_contra hu
      exact hx ⟨subset_closure hh,hu⟩
    filter_upwards [eventual_interior hA hi] with i he
    simp [layer,gap_eq_zero.mpr he,gap_eq_zero.mpr hh]
  have hn := gap_pos.mpr hh
  have hd := (gap_tendsto hA x).norm
  have hn' : ‖gap K x‖ ≠ r := fun he => hy (gap_level_frontier hr he)
  rcases hn'.lt_or_gt with hl|hl
  · filter_upwards [hd.eventually (Ioo_mem_nhds hn hl)] with i hi
    exact iff_of_true hi ⟨hn,hl⟩
  filter_upwards [hd.eventually (lt_mem_nhds hl)] with i hi
  exact iff_of_false (fun h => (not_lt.mpr hi.le) h.2) (fun h => (not_lt.mpr hl.le) h.2)

end CapillaryLp.Steiner
