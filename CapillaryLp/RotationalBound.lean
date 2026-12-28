import CapillaryLp.Touch

/-! # The constant in the graph Hessian bound -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory
namespace Rotation

variable {a b c t r p Q H l M : ℝ} {φ : E n → ℝ}

def factor (n k : ℕ) (H M p : ℝ) :=
  ((n.choose k:ℝ) / (M ^ (p-1) * H)) ^ ((k:ℝ)⁻¹)

theorem factor_pos (hkn : k ≤ n) (hH : 0 < H) (hM : 1 ≤ M) (p : ℝ) :
    0 < factor n k H M p := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hm := zero_lt_one.trans_le hM
  unfold factor
  positivity

theorem estimate (hk : 1 ≤ k) (hkn : k ≤ n) (hH : 0 < H) (hM : 1 ≤ M)
    (hu : Solves R k Q φ u) (hφ : ∀ y ∈ disk n R, φ y ≤ H) (hq : Q ∈ Icc 1 p)
    (hm : ∀ y ∈ disk n R, support u y ≤ M) (hx : x ∈ disk n R) :
    (factor n k H M p)^k * sigma k u x ≤ (n.choose k:ℝ) := by
  have hp := zero_lt_one.trans_le hM
  have ht := factor_pos hkn hH hM p
  have he : support u x ^ (Q-1) ≤ M^(p-1) :=
    (Real.rpow_le_rpow (support_pos hu.pos _ hx).le (hm _ hx) (sub_nonneg.mpr hq.1)).trans
      (Real.rpow_le_rpow_of_exponent_le hM (sub_le_sub_right hq.2 1))
  have hs : sigma k u x ≤ M^(p-1) * H := by
    rw [hu.eqn x hx]
    exact (mul_le_mul_of_nonneg_left (hφ _ hx)
      (Real.rpow_pos_of_pos (support_pos hu.pos _ hx) _).le).trans
      (mul_le_mul_of_nonneg_right he hH.le)
  refine (mul_le_mul_of_nonneg_left hs (pow_nonneg ht.le k)).trans ?_
  rw [factor,Real.rpow_inv_natCast_pow (by positivity) (by omega),
    div_mul_cancel₀ _ (by positivity)]

def minimumSupport (n k : ℕ) (θ l p : ℝ) :=
  (l / (n.choose k:ℝ)) ^ (1 / (k+1-p:ℝ)) * (1 - Real.cos θ) ^ ((k:ℝ) / (k+1-p:ℝ))

theorem minimumSupport_pos (hθ : Acute θ) (hkn : k ≤ n) (hl : 0 < l) (p : ℝ) :
    0 < minimumSupport n k θ l p := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hd : 0 < 1 - Real.cos θ := sub_pos.mpr (cos_lt_one hθ)
  unfold minimumSupport
  positivity


end Rotation

end CapillaryLp

