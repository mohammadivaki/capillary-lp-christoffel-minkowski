import CapillaryLp.MdOrder
import CapillaryLp.Maclaurin

/-! # Bounds for det(I + t A) from a single symmetric function -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix Finset

variable {A : Mat n} {t : ℝ} {k : ℕ}

theorem det_lower (ha : A.PosSemidef) (ht : 0 ≤ t) (hk : k ≤ n) :
    md k A 1 * t^k ≤ (1 + t • A).det := by
  rw [det_binomial]
  have h : 1 ≤ (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hp (j : ℕ) := md_nonneg ha PosSemidef.one j
  refine le_trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_left (hp k) h) (pow_nonneg ht k)) ?_
  exact single_le_sum (f := fun j => (n.choose j : ℝ) * md j A 1 * t^j)
    (fun j _ => mul_nonneg (mul_nonneg (by positivity) (hp j)) (pow_nonneg ht _))
    (mem_range.mpr (by omega))

theorem det_term_upper (ha : A.PosDef) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (h : md k (t • A) 1 ≤ 1) {j : ℕ} (hj : j ≤ n) :
    md j A 1 * t^j ≤ t^(k-1) * md j A 1 + 1 := by
  have ht0 := zero_lt_one.trans_le ht
  have hp := md_pos ha PosDef.one j
  rcases lt_or_ge j k with h'|h'
  · rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht (by omega : j ≤ k-1)) hp.le).trans
      (le_add_of_nonneg_right zero_le_one)
  have he := md_high (ha.smul ht0) hk h' hj h
  rw [md_smul j hj] at he
  rw [mul_comm]
  exact he.trans (le_add_of_nonneg_left (by positivity))

theorem det_upper (ha : A.PosDef) (ht : 1 ≤ t) (hk : 1 ≤ k)
    (h : md k (t • A) 1 ≤ 1) :
    (1 + t • A).det ≤ t^(k-1) * (1 + A).det + 2^n := by
  have he : (1 + A).det = ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) * md j A 1 := by
    simpa using det_binomial A 1 1
  have hc : (2:ℝ)^n = ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) := by
    exact_mod_cast (Nat.sum_range_choose n).symm
  rw [he,hc,det_binomial,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j hj => ?_
  have hd := det_term_upper ha ht hk h (Nat.le_of_lt_succ (mem_range.mp hj))
  linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) (n.choose j))]


end CapillaryLp

