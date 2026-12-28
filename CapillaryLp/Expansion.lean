import CapillaryLp.Tube
import CapillaryLp.Binomial

/-! # Finiteness, support and uniqueness of the local coefficients -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable [MeasurableSpace V] [BorelSpace V]
variable {B C : ℕ → Measure V}


namespace Expansion

theorem apply (h : Expansion K B) (hr : 0 < r) (W : Set V) :
    tube K r W = ∑ l ∈ Finset.range (finrank ℝ V), coeff l r * B l W := by
  rw [h _ hr,sum_apply]
  rfl

theorem bound (h : Expansion K B) (hl : l < finrank ℝ V) (W : Set V) :
    B l W ≤ (l+1:ℝ≥0∞) * tube K 1 W := by
  rw [mul_comm,← ENNReal.div_le_iff (by positivity) (by finiteness),h.apply one_pos]
  have he : B l W / (l + 1 : ℝ≥0∞) = coeff l 1 * B l W := by
    rw [coeff,one_pow,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,
      ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_one,
      one_div,div_eq_mul_inv,mul_comm]
  rw [he]
  exact Finset.single_le_sum (f:=fun i => coeff i 1 * B i W) (fun _ _ => bot_le)
    (Finset.mem_range.mpr hl)

theorem finite (h : Expansion K B) (hl : l < finrank ℝ V) : IsFiniteMeasure (B l) :=
  ⟨(h.bound hl univ).trans_lt (ENNReal.mul_lt_top (by finiteness) (measure_lt_top _ _))⟩

theorem concentrated (h : Expansion K B) (hl : l < finrank ℝ V) :
    B l (sphere 0 1)ᶜ = 0 := by
  refine le_antisymm ?_ (show 0 ≤ B l (sphere 0 1)ᶜ from bot_le)
  simpa only [tube_support,mul_zero] using h.bound hl (sphere 0 1)ᶜ

theorem unit_ae (h : Expansion K B) (hl : l < finrank ℝ V) : ∀ᵐ u ∂B l, ‖u‖ = 1 :=
  (show ∀ᵐ u ∂B l, u ∈ sphere (0:V) 1 from ae_iff.mpr (h.concentrated hl)).mono
    fun _ hu => mem_sphere_zero_iff_norm.mp hu

theorem real (h : Expansion K B) (hr : 0 < r) (W : Set V) :
    (tube K r).real W / r =
      ∑ l ∈ Finset.range (finrank ℝ V), (B l).real W / (l+1:ℝ) * r^l := by
  have hfin (j) (hj : j ∈ Finset.range (finrank ℝ V)) : coeff j r * B j W ≠ ∞ := by
    let _ := h.finite (Finset.mem_range.mp hj)
    exact ENNReal.mul_ne_top (coeff_ne_top _ _) (measure_ne_top _ _)
  rw [measureReal_def,h.apply hr,ENNReal.toReal_sum hfin,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_mul,coeff_real hr.le,measureReal_def,pow_succ]
  field_simp

theorem unique (h : Expansion K B) (h' : Expansion K C) (hl : l < finrank ℝ V) : B l = C l := by
  let _ := h.finite hl
  let _ := h'.finite hl
  ext W _
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  have he (r) (hr : 0 < r) := (h.real hr W).symm.trans (h'.real hr W)
  rw [show finrank ℝ V = (finrank ℝ V - 1) + 1 by omega] at he
  exact (div_left_inj₀ (show (l+1:ℝ) ≠ 0 by positivity)).mp
    (coeff_unique he (show l ≤ finrank ℝ V - 1 by omega))

end Expansion

end CapillaryLp.Steiner
