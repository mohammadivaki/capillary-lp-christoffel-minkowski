import CapillaryLp.SweepVolume
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # Equality in the integrated tangent inequality -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory

theorem disk_dense (n : ℕ) (hR : 0 < R) : disk n R ⊆ closure (interior (disk n R)) := by
  have hs : ball (0 : E n) R ⊆ interior (disk n R) :=
    interior_maximal ball_subset_closedBall isOpen_ball
  simpa only [closure_ball _ hR.ne'] using closure_mono hs

theorem eqOn_of_integral_le (hR : 0 < R) (hu : ContinuousOn u (disk n R))
    (hv : ContinuousOn v (disk n R)) (h : ∀ x ∈ disk n R, u x ≤ v x)
    (hi : (∫ x in disk n R, v x) ≤ ∫ x in disk n R, u x) :
    EqOn u v (disk n R) := by
  have ha : u ≤ᵐ[volume.restrict (disk n R)] v :=
    (ae_restrict_iff' (disk_compact n R).measurableSet).mpr (Eventually.of_forall h)
  have hiu := hu.integrableOn_compact (μ := volume) (disk_compact n R)
  have hiv := hv.integrableOn_compact (μ := volume) (disk_compact n R)
  exact Measure.eqOn_of_ae_eq
    ((integral_eq_iff_of_ae_le hiu hiv ha).mp ((integral_mono_ae hiu hiv ha).antisymm hi))
    hu hv (disk_dense n hR)

theorem disk_integral_pos (hR : 0 < R) (hu : ContinuousOn u (disk n R))
    (h : ∀ x ∈ disk n R, 0 ≤ u x) (hx : x ∈ disk n R) (hp : 0 < u x) :
    0 < ∫ y in disk n R, u y := by
  by_contra! hle
  have he := eqOn_of_integral_le hR (continuousOn_const (c := (0:ℝ))) hu h (by simpa)
  exact hp.ne (he hx)

theorem young_strict {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y)
    (hne : x ≠ y) :
    (a+1)*y*x^a < a*x*x^a + y*y^a := by
  have hs : -1 ≤ y/x - 1 := by linarith [div_pos hy hx]
  have hs' : y/x - 1 ≠ 0 := sub_ne_zero.mpr (fun e => hne (by
    rw [div_eq_iff hx.ne',one_mul] at e; exact e.symm))
  have h := one_add_mul_self_lt_rpow_one_add hs hs' (show 1 < a+1 by linarith)
  rw [add_sub_cancel,Real.div_rpow hy.le hx.le,Real.rpow_add_one hy.ne',
    Real.rpow_add_one hx.ne',lt_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hx _) hx)] at h
  field_simp at h
  nlinarith only [h]

theorem young_le {a x y : ℝ} (ha : 0 < a) (hx : 0 < x) (hy : 0 < y) :
    (a+1)*y*x^a ≤ a*x*x^a + y*y^a := by
  rcases eq_or_ne x y with h|h
  · subst y; exact le_of_eq (by ring)
  · exact (young_strict ha hx hy h).le

theorem young_scaled {a t x y U V : ℝ} (ha : 0 < a) (ht : 0 < t)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < U)
    (he : U / x^a = V / y^a) :
    (a+1)*t * (y*U) ≤ a * (x*U) + t^(a+1) * (y*V) ∧
    ((a+1)*t * (y*U) = a * (x*U) + t^(a+1) * (y*V) → x = t*y) := by
  let c := U / x^a
  have hc : 0 < c := div_pos hu (Real.rpow_pos_of_pos hx a)
  have hx' : x^a * c = U := mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx _).ne'
  have hy' : y^a * c = V := by
    unfold c
    rw [he,mul_div_cancel₀ _ (Real.rpow_pos_of_pos hy _).ne']
  have h1 : (a+1) * (t*y) * x^a * c = (a+1)*t * (y*U) := by rw [← hx']; ring
  have h2 : (a*x*x^a + t*y*(t*y)^a)*c = a * (x*U) + t^(a+1) * (y*V) := by
    rw [← hx',← hy',Real.mul_rpow ht.le hy.le,Real.rpow_add_one ht.ne']
    ring
  rw [← h1,← h2]
  exact ⟨mul_le_mul_of_nonneg_right (young_le ha hx (mul_pos ht hy)) hc.le,
    fun he => Classical.byContradiction fun hn =>
      (mul_lt_mul_of_pos_right (young_strict ha hx (mul_pos ht hy) hn) hc).ne he⟩


end CapillaryLp

