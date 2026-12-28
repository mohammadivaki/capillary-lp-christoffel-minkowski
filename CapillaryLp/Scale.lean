import CapillaryLp.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Uniform scalar estimates for an interval of exponents -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {a b L H X Y A B C U V P Q : ℝ} {k : ℕ}

theorem scale_lower (ha : a ≤ b) (hb : b < k) (hx : 0 < X) (hl : 0 < L)
    (h : L * X^a ≤ X^k) : min 1 (L ^ ((k:ℝ)-b)⁻¹) ≤ X := by
  rcases le_total 1 X with h1|h1
  · exact (min_le_left _ _).trans h1
  apply (min_le_right _ _).trans
  have he : 0 < (k:ℝ) - b := sub_pos.mpr hb
  have h2 : L ≤ X ^ ((k:ℝ)-b) := by
    rw [Real.rpow_sub hx,Real.rpow_natCast,le_div_iff₀ (Real.rpow_pos_of_pos hx _)]
    exact (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hx h1 ha) hl.le).trans h
  exact (Real.rpow_le_rpow hl.le h2 (inv_pos.mpr he).le).trans_eq
    (Real.rpow_rpow_inv hx.le he.ne')

theorem scale_upper (ha : a ≤ b) (hb : b < k) (hx : 0 < X) (hh : 0 < H)
    (h : X^k ≤ H * X^a) : X ≤ max 1 (H ^ ((k:ℝ)-b)⁻¹) := by
  rcases le_total X 1 with h1|h1
  · exact h1.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have he : 0 < (k:ℝ) - b := sub_pos.mpr hb
  have h2 : X ^ ((k:ℝ)-b) ≤ H := by
    rw [Real.rpow_sub hx,Real.rpow_natCast,div_le_iff₀ (Real.rpow_pos_of_pos hx _)]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 ha) hh.le)
  exact (Real.rpow_rpow_inv hx.le he.ne').symm.le.trans (Real.rpow_le_rpow
    (Real.rpow_pos_of_pos hx _).le h2 (inv_pos.mpr he).le)

theorem scale_from_af (hx : 0 < X) (hy : 0 < Y) (ha : 0 < A) (hv : 0 < V)
    (hp : 0 < P) (hq : 0 < Q) (hu : A*X*Y ≤ U) (hp' : P ≤ B*Y) (hq' : Q ≤ C*X)
    (h₁ : U^k * V ≤ P^(k+1)) (h₂ : V^k * U ≤ Q^(k+1)) :
    V^k * A / C^(k+1) * Y ≤ X^k ∧ X^k ≤ B^(k+1) / (A^k * V) * Y := by
  have hc : 0 < C := pos_of_mul_pos_left (hq.trans_le hq') hx.le
  have h₃ := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hu k) hv.le).trans
    (h₁.trans (pow_le_pow_left₀ hp.le hp' _))
  have h₄ := (mul_le_mul_of_nonneg_left hu (pow_pos hv k).le).trans
    (h₂.trans (pow_le_pow_left₀ hq.le hq' _))
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hx
    rw [mul_pow,pow_succ X] at h₄
    linarith only [h₄]
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (pow_pos hy k)
    rw [mul_pow,mul_pow,mul_pow,pow_succ Y] at h₃
    linarith only [h₃]

theorem scale_bounds (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hv : 0 < V) (hk : b < k) :
    ∃ l h : ℝ, 0 < l ∧ l ≤ 1 ∧ 1 ≤ h ∧
    ∀ a X U P Q : ℝ, a ≤ b → 0 < X → 0 < P → 0 < Q →
      A*X*X^a ≤ U → P ≤ B*X^a → Q ≤ C*X →
      U^k * V ≤ P^(k+1) → V^k * U ≤ Q^(k+1) → l ≤ X ∧ X ≤ h := by
  refine ⟨min 1 ((V^k * A / C^(k+1)) ^ ((k:ℝ)-b)⁻¹),
    max 1 ((B^(k+1) / (A^k * V)) ^ ((k:ℝ)-b)⁻¹),by positivity,min_le_left _ _,le_max_left _ _,?_⟩
  intro a X U P Q hab hx hp hq hu hp' hq' h₁ h₂
  obtain ⟨hl,hh⟩ := scale_from_af hx (Real.rpow_pos_of_pos hx a) ha hv hp hq hu hp' hq' h₁ h₂
  exact ⟨scale_lower hab hk hx (by positivity) hl,scale_upper hab hk hx (by positivity) hh⟩


end CapillaryLp

