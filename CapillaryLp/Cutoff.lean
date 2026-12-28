import CapillaryLp.Clamp

/-! # A global Hölder bound for the extension -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

namespace PolynomialData

variable {m d j : ℕ} {a b : E n}

open MeasureTheory
open scoped NNReal

variable {g f : E n → ℝ} {S T : ℝ} {α K : ℝ≥0}

theorem cutoff_holder (hα : α ≤ 1) (R : ℝ) (x y : E n) :
    |cutoff R x - cutoff R y| ≤ dist x y ^ (α:ℝ) := by
  rcases le_total (dist x y) 1 with h|h
  · have hh := (cutoff_lip n R).dist_le_mul x y
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at hh
    exact hh.trans (by
      simpa using Real.rpow_le_rpow_of_exponent_ge' dist_nonneg h α.coe_nonneg (show (α:ℝ) ≤ 1 by exact_mod_cast hα))
  · have h1 := cutoff_bounds R x
    have h2 := cutoff_bounds R y
    exact le_trans (abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩)
      (Real.one_le_rpow h α.coe_nonneg)

theorem extend_holder (hR : 0 < R) (hα : 0 < α) (ha : α ≤ 1)
    (hf : HolderOnWith K α f (disk n R)) :
    ∃ B : ℝ≥0, HolderWith B α (extend R f) ∧ ∀ x, |extend R f x| ≤ B := by
  let L : ℝ≥0 := K * (2:ℝ≥0) ^ (α:ℝ)
  let g := f ∘ clamp R
  have hg : HolderWith L α g := by
    simpa [L,g] using hf.comp_holderWith (holderWith_one.mpr (clamp_lip n hR)) (clamp_mem hR)
  obtain ⟨M,hM⟩ := (disk_compact n R).bddAbove_image (hf.continuousOn hα).abs
  have hb (x : E n) : |g x| ≤ (M.toNNReal : ℝ) :=
    le_trans (hM ⟨_,clamp_mem hR x,rfl⟩) (Real.le_coe_toNNReal _)
  have hc (x : E n) : |cutoff R x| ≤ 1 :=
    (abs_of_nonneg (cutoff_bounds R x).1).trans_le (cutoff_bounds R x).2
  refine ⟨L + M.toNNReal,holderOnWith_univ.mp (HolderOnWith.of_dist_le ?_),?_⟩
  · intro x _ y _
    have hl := hg.dist_le x y
    rw [Real.dist_eq] at hl
    rw [Real.dist_eq,NNReal.coe_add,add_mul]
    change |cutoff R x * g x - cutoff R y * g y| ≤ _
    rw [show cutoff R x * g x - cutoff R y * g y =
      cutoff R x * (g x - g y) + g y * (cutoff R x - cutoff R y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (hc _)).trans hl)
      (mul_le_mul (hb _) (cutoff_holder ha R x y) (abs_nonneg _) (by positivity))
  · intro x
    rw [extend,abs_mul,NNReal.coe_add]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (hc _)).trans (hb x)).trans
      (le_add_of_nonneg_left L.coe_nonneg)

end PolynomialData


end CapillaryLp

