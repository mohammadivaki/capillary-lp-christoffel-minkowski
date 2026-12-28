import CapillaryLp.RankOne
import CapillaryLp.BoundaryEstimate

/-! # The mixed density in the centered chart -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {z : E n} {k : ℕ}

theorem mat_congr_entry (L : E n →L[ℝ] E n) (H : Mat n) (i j : Fin n) :
    ((mat L)ᵀ * H * mat L) i j = form H (L (e j)) (L (e i)) := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  rfl

theorem Hess_pull (h : factor x z ≠ 0) (hu : ContDiffAt ℝ 2 u (recenter x z)) :
    Hess (pull x u) z = factor x z •
      ((mat (fderiv ℝ (recenter x) z))ᵀ * Hess u (recenter x z) * mat (fderiv ℝ (recenter x) z)) := by
  ext i j
  rw [Hess_apply,D2_pull h hu,Matrix.smul_apply,mat_congr_entry,form_Hess hu,smul_eq_mul,
    (hu.isSymmSndFDerivAt (by norm_num)).eq]

theorem D_recenter_ne (h : factor x z ≠ 0) {b : E n} (hb : b ≠ 0) :
    fderiv ℝ (recenter x) z b ≠ 0 := by
  intro he
  have hd : (mat (fderiv ℝ (recenter x) z)).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨b.ofLp,by simpa,?_⟩
    rw [mat_mulVec,he]
    rfl
  rw [det_recenter h] at hd
  exact inv_ne_zero (pow_ne_zero _ h) hd

theorem pull_pos (h : 0 < factor x z) (hu : ContDiffAt ℝ 2 u (recenter x z))
    (hp : ∀ b, b ≠ 0 → 0 < D2 u (recenter x z) b b) :
    (Hess (pull x u) z).PosDef := by
  apply Hess_pos (pull_cd h.ne' hu)
  intro b hb
  rw [D2_pull h.ne' hu]
  exact mul_pos h (hp _ (D_recenter_ne h.ne' hb))

theorem md_congr (k : ℕ) (H P J : Mat n) :
    md k (Jᵀ * H * J) (Jᵀ * P * J) = J.det^2 * md k H P := by
  rw [md,md,sq,← det_transpose J]
  have he := mixedDiscriminant_mul_left_right (copies n k H P) Jᵀ J
  rw [det_transpose] at he ⊢
  rw [← he]
  congr 1
  funext i
  by_cases hi : i.val < k <;> simp [copies,hi]

theorem area_pull (h : factor x z ≠ 0) (hu : ContDiffAt ℝ 2 u (recenter x z)) (hk : k ≤ n) :
    mixedHess k (pull x u) (pull x w) z =
      area k u (recenter x z) / factor x z ^ (n + 2) := by
  unfold area mixedHess
  rw [Hess_pull h hu,Hess_pull h (w_cd2 _),md_smul k hk,md_smul_right hk,
    md_congr,det_recenter h,← mul_assoc,← pow_add,Nat.add_sub_of_le hk,
    pow_succ,pow_add (factor x z) n 2]
  field_simp
  rw [pow_succ (factor x z) n]
  ring

end CapillaryLp

