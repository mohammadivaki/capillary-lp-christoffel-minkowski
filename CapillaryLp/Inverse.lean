import CapillaryLp.InverseExpansion
import CapillaryLp.Reciprocal

/-! # The differential form of inverse concavity -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {H P Y Z : Mat n} {a b : E n}

theorem inverse_concavity (hk : 1 ≤ k) (hkn : k ≤ n) (hh : H.PosDef)
    (hy : Y.IsHermitian) (x : E n) :
    DD (recipSigma k x) H Y Y ≤ 2 * lin k x H (Y * H⁻¹ * Y) := by
  let Z := Y * H⁻¹ * Y
  let A (t : ℝ) := H + t • Y + t^2 • Z
  have ha : A 0 = H := by simp [A]
  have h0 := scaledSigma_pos hkn hh x
  have hp : 0 < scaledSigma k x (A 0) := by rw [ha]; exact h0
  have he : JetBound k (fun t => scaledSigma k x (A t)) := by
    simp only [scaledSigma,mul_comm ((n.choose k:ℝ) * w x ^ 2)]
    exact (md_inverse_jet hk hkn hh (flatMetric_pos x).posSemidef hy).mul
      (mul_nonneg (by positivity) (sq_nonneg _))
  obtain ⟨a,b,hj,hb⟩ := he.reciprocal hk hp
  have hc : Jet A Y ((2:ℝ) • Z) := Jet.poly H Y Z
  have he' := (hc.comp (recipSigma_fixed hp)).unique hj
  rw [ha,map_smul,smul_eq_mul] at he'
  rw [lin]
  change _ ≤ (2:ℝ) * (- ((fderiv ℝ (recipSigma k x) H) Z))
  rw [mul_neg,le_neg_iff_add_nonpos_right]
  exact he'.le.trans hb

theorem lin_self (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 0 < scaledSigma k x H) :
    lin k x H H = recipSigma k x H := by
  have h0 : 0 < (n.choose k:ℝ) * w x^2 :=
    mul_pos (by exact_mod_cast Nat.choose_pos hkn) (pow_pos (w_pos x) _)
  have he : 0 < md k H (flatMetric x) := pos_of_mul_pos_right hp h0.le
  rw [lin_eq hk hkn hp,slot_left hk hkn,div_mul_cancel₀ _ he.ne']

theorem lin_nn (hk : 1 ≤ k) (hkn : k ≤ n) (hh : H.PosSemidef)
    (hp : 0 < scaledSigma k x H) (hy : Y.PosSemidef) : 0 ≤ lin k x H Y := by
  rw [lin_eq hk hkn hp]
  exact mul_nonneg (div_nonneg (Real.rpow_nonneg hp.le _)
    (md_nonneg hh (flatMetric_pos x).posSemidef _)) (slot_nn hh (flatMetric_pos x).posSemidef hy k)

end CapillaryLp

