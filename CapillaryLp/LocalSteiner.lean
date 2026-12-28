import CapillaryLp.LocalArea

/-! # The standard local Steiner formula, including the outer level -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable [MeasurableSpace V] [BorelSpace V]
variable {B C : ℕ → Measure V}


def parallelSet (K : ConvexBody V) (r : ℝ) (W : Set V) :=
  {x | 0 < ‖gap K x‖ ∧ ‖gap K x‖ ≤ r ∧ unit (gap K x) ∈ W}

theorem parallel_volume (K : ConvexBody V) (hr : 0 < r) (hW : MeasurableSet W) :
    volume (parallelSet K r W) = tube K r W := by
  rw [tube_apply K r hW]
  apply measure_congr
  have hn : ∀ᵐ x, x ∉ frontier (thickening r (K : Set V)) :=
    ae_iff.mpr (by simpa using (K.convex.thickening r).addHaar_frontier volume)
  filter_upwards [hn] with x hx
  exact ⟨fun h => ⟨h.1,h.2.1.lt_of_ne (fun he => hx (gap_level_frontier hr he)),h.2.2⟩,
    fun h => ⟨h.1,h.2.1.le,h.2.2⟩⟩

theorem tube_real (K : ConvexBody V) (hr : 0 < r) (W : Set V) :
    (tube K r).real W = ∑ l ∈ Finset.range (finrank ℝ V),
      (term K l).real W * (r^(l+1)/(l+1:ℝ)) := by
  rw [measureReal_def,(expansion K).apply hr,ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [ENNReal.toReal_mul,coeff_real hr.le,measureReal_def,mul_comm]
  exact fun _ _ => ENNReal.mul_ne_top (coeff_ne_top _ _) (measure_ne_top _ _)

theorem choose_ratio (hk : k < d) :
    ((d-1).choose k : ℝ) / ((d-1-k:ℕ)+1:ℝ) = (d.choose k : ℝ) / d := by
  have hd : d ≠ 0 := by omega
  have he := Nat.choose_mul_succ_eq (d-1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d),show d-k = d-1-k+1 by omega] at he
  rw [div_eq_div_iff (by positivity) (by positivity)]
  exact_mod_cast he

theorem standard_steiner (K : ConvexBody V) (hr : 0 < r) (hW : MeasurableSet W) :
    volume.real (parallelSet K r W) = (finrank ℝ V : ℝ)⁻¹ *
      ∑ k ∈ Finset.range (finrank ℝ V), ((finrank ℝ V).choose k : ℝ) *
        r^(finrank ℝ V - k) * (areaMeasure K k).real W := by
  rw [show volume.real (parallelSet K r W) = (tube K r).real W from
    congrArg ENNReal.toReal (parallel_volume K hr hW),tube_real K hr,
    ← Finset.sum_range_reflect,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hi := Finset.mem_range.mp hk
  rw [term_eq K (k:=k) (by omega),measureReal_def,smul_apply,smul_eq_mul,ENNReal.toReal_mul,
    ENNReal.toReal_natCast,measureReal_def,show finrank ℝ V - 1 - k + 1 = finrank ℝ V - k by omega]
  have hh := choose_ratio hi
  linear_combination ((areaMeasure K k) W).toReal * r^(finrank ℝ V - k) * hh

end CapillaryLp.Steiner
