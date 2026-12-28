import CapillaryLp.Area
import TauCeti.Topology.MetricSpace.Holder

/-! # A compactly supported extension of a Hölder function -/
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

def clamp (R : ℝ) (x : E n) := (R / max R ‖x‖) • x

theorem clamp_mem (hR : 0 < R) (x : E n) : clamp R x ∈ disk n R := by
  have hh : 0 < max R ‖x‖ := hR.trans_le (le_max_left _ _)
  rw [mem_disk,clamp,norm_smul,Real.norm_of_nonneg (div_pos hR hh).le,div_mul_eq_mul_div,
    div_le_iff₀ hh]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

theorem clamp_eq (hR : 0 < R) (hx : x ∈ disk n R) : clamp R x = x := by
  rw [clamp,max_eq_left (mem_disk.mp hx),div_self hR.ne',one_smul]

theorem clamp_lip (n : ℕ) (hR : 0 < R) : LipschitzWith 2 (clamp (n := n) R) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let A := max R ‖x‖
  let B := max R ‖y‖
  have ha : R ≤ A := le_max_left _ _
  have hb : R ≤ B := le_max_left _ _
  have ha' := hR.trans_le ha
  have hb' := hR.trans_le hb
  have he : |B-A| ≤ ‖x-y‖ := by
    have hh := (lipschitzWith_one_norm.const_max R).dist_le_mul y x
    simpa [Real.dist_eq,dist_eq_norm,norm_sub_rev y x,A,B] using hh
  have ht : A • (clamp R x - clamp R y) = R • (x-y) + (B-A) • clamp R y := by
    have h1 : A • clamp R x = R • x := by rw [clamp,smul_smul,mul_div_cancel₀ _ ha'.ne']
    have h2 : B • clamp R y = R • y := by rw [clamp,smul_smul,mul_div_cancel₀ _ hb'.ne']
    rw [smul_sub,h1,sub_smul,h2,smul_sub]
    abel
  have hl := norm_add_le (R • (x-y)) ((B-A) • clamp R y)
  rw [← ht,norm_smul,norm_smul,norm_smul,Real.norm_of_nonneg ha'.le,
    Real.norm_of_nonneg hR.le,Real.norm_eq_abs] at hl
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_ofNat]
  apply le_of_mul_le_mul_left _ ha'
  have hu := mul_le_mul he (mem_disk.mp (clamp_mem hR y)) (norm_nonneg _) (norm_nonneg _)
  linarith only [hu,hl,mul_le_mul_of_nonneg_right ha (norm_nonneg (x-y))]

def cutoff (R : ℝ) (x : E n) := max 0 (min 1 (R+1-‖x‖))

theorem cutoff_bounds (R : ℝ) (x : E n) : cutoff R x ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem cutoff_lip (n : ℕ) (R : ℝ) : LipschitzWith 1 (cutoff (n := n) R) := by
  have hh : LipschitzWith 1 (fun x : E n => R+1-‖x‖) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_sub_left]
    exact lipschitzWith_one_norm.dist_le_mul x y
  exact (hh.const_min 1).const_max 0

def extend (R : ℝ) (f : E n → ℝ) (x : E n) := cutoff R x * f (clamp R x)

theorem extend_eq (hR : 0 < R) (f : E n → ℝ) : EqOn (extend R f) f (disk n R) := by
  intro x hx
  have hh := mem_disk.mp hx
  rw [extend,clamp_eq hR hx,cutoff,min_eq_left (by linarith),max_eq_right zero_le_one,one_mul]

theorem extend_zero (f : E n → ℝ) (hx : R+1 ≤ ‖x‖) : extend R f x = 0 := by
  rw [extend,cutoff,max_eq_left (min_le_of_right_le (by linarith)),zero_mul]

end PolynomialData


end CapillaryLp

