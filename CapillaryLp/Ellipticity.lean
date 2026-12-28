import CapillaryLp.SlotStrict

/-! # Ellipticity on the semidefinite part of the positive level set -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {H P Y Z : Mat n} {a b : E n}

def action (n : ℕ) : Mat n →L[ℝ] E n →L[ℝ] E n :=
  (LinearMap.mk₂ ℝ act act_add act_smul
    (fun _ _ _ => by simp [act,mulVec_add])
    (fun _ _ _ => by simp [act,mulVec_smul])).toContinuousBilinearMap

def tensor (n : ℕ) : E n →L[ℝ] E n →L[ℝ] Mat n :=
  (LinearMap.mk₂ ℝ outer
    (fun _ _ _ => by simp [outer,add_vecMulVec])
    (fun _ _ _ => by simp [outer,smul_vecMulVec])
    (fun _ _ _ => by simp [outer,vecMulVec_add])
    (fun _ _ _ => by simp [outer,vecMulVec_smul])).toContinuousBilinearMap

def symTensor (n : ℕ) : E n →L[ℝ] E n →L[ℝ] Mat n := 
  (LinearMap.mk₂ ℝ symOuter
    (fun _ _ _ => by simp [symOuter,outer,add_vecMulVec,vecMulVec_add]; abel)
    (fun _ _ _ => by simp [symOuter,outer,smul_vecMulVec,vecMulVec_smul,smul_add])
    (fun _ _ _ => by simp [symOuter,outer,add_vecMulVec,vecMulVec_add]; abel)
    (fun _ _ _ => by simp [symOuter,outer,smul_vecMulVec,vecMulVec_smul,smul_add])).toContinuousBilinearMap

theorem form_upper (H : Mat n) (a : E n) : form H a a ≤ ‖action n H‖ * ‖a‖^2 := by
  rw [← inner_act,pow_two,← mul_assoc]
  exact ((le_abs_self _).trans (xy_estimate _ _)).trans
    (mul_le_mul_of_nonneg_right ((action n H).le_opNorm a) (norm_nonneg _))

theorem flatMetric_lower (x a : E n) : ‖a‖^2 ≤ w x^2 * form (flatMetric x) a a := by
  rw [flatMetric,form_smul,form_Hess (w_cd2 x),← mul_assoc,← pow_succ]
  exact w_lower x a

theorem le_flatMetric (hh : H.IsHermitian) (x : E n) :
    ((‖action n H‖ * w x ^ 2) • flatMetric x - H).PosSemidef := by
  refine psd_form (((flatMetric_pos x).posSemidef.smul
    (mul_nonneg (norm_nonneg (action n H)) (sq_nonneg _))).isHermitian.sub hh) fun a => ?_
  rw [form_sub,form_smul,mul_assoc,sub_nonneg]
  exact (form_upper H a).trans (mul_le_mul_of_nonneg_left (flatMetric_lower x a) (norm_nonneg _))

theorem lin_strict (hk : 1 ≤ k) (hkn : k < n)
    (hh : H.PosSemidef) (hp : 0 < scaledSigma k x H) (ha : a ≠ 0) :
    0 < lin k x H (outer a a) := by
  have hc : 0 < (n.choose k:ℝ) * w x^2 :=
    mul_pos (by exact_mod_cast Nat.choose_pos hkn.le) (pow_pos (w_pos x) _)
  have he : 0 < md k H (flatMetric x) := pos_of_mul_pos_right hp hc.le
  rw [lin_eq hk hkn.le hp]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hp _) he)
    (slot_strict hk hkn hh (flatMetric_pos x) he (le_flatMetric hh.isHermitian x) ha)

theorem lin_eq_zero (hk : 1 ≤ k) (hkn : k < n)
    (hh : H.PosSemidef) (hp : 0 < scaledSigma k x H)
    (hy : Y.PosSemidef) (he : lin k x H Y = 0) : Y = 0 := by
  obtain ⟨v,hv⟩ := psd_rank_sum hy
  rw [hv,map_sum] at he
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    lin_nn hk hkn.le hh hp (posSemidef_vecMulVec_self (v i)))).mp he
  rw [hv]
  refine Finset.sum_eq_zero fun i hi => ?_
  have h : WithLp.toLp 2 (v i) = 0 := by
    by_contra ht
    exact (lin_strict hk hkn hh hp ht).ne' (h0 i hi)
  have hv' : v i = 0 := by simpa using h
  simp [hv']

end CapillaryLp

