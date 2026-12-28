import CapillaryLp.MixedUnrestricted
import CapillaryLp.SurfaceMeasure
import CapillaryLp.Slot

/-! # The mixed discriminant of the raised spherical Hessians -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix Function

variable {g f s : E n → ℝ} {k : ℕ} {a b : ℝ} {U : Fin n → E n → ℝ}

open scoped MatrixOrder

theorem discriminant_scale (A : Fin n → Mat n) (t : ℝ) :
    mixedDiscriminant (fun i => t • A i) = t^n * mixedDiscriminant A := by
  simpa only [Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one,Matrix.det_smul,Matrix.det_one,
    Fintype.card_fin,mul_one] using mixedDiscriminant_mul_left_right A (t • 1) 1

theorem discriminant_raised {B : Mat n} (hb : B.PosDef) (A : Fin n → Mat n) :
    mixedDiscriminant (fun i => raised B (A i)) = mixedDiscriminant A / B.det := by
  unfold raised
  rw [mixedDiscriminant_mul_left_right,← det_mul,CFC.sqrt_mul_sqrt_self _ hb.inv.posSemidef.nonneg,
    det_nonsing_inv,Ring.inverse_eq_inv,div_eq_inv_mul]

/-- Evaluation of the polarization in an orthonormal frame for the round metric. -/
def mixedRadii (U : Fin n → E n → ℝ) (x : E n) :=
  mixedDiscriminant (fun i => raised (gMat x) (tauMat (U i) x))

theorem mixedRadii_eq (h : ∀ i, ContDiffAt ℝ 2 (U i) x) :
    mixedRadii U x = mixedDiscriminant (fun i => Hess (lift (U i)) x) / (Hess w x).det := by
  rw [mixedRadii,discriminant_raised (gMat_pos x)]
  simp_rw [fun i => tauMat_eq (h i)]
  rw [discriminant_scale,gMat_eq,Matrix.det_smul,Fintype.card_fin]
  exact mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero (w_pos x).ne'))

theorem mixedRadii_support (X : Fin n → Caps n R) (hx : x ∈ disk n R) :
    mixedRadii (fun i => support (X i).val) x = mixedDensity X x / (Hess w x).det := by
  rw [mixedRadii_eq (fun i => support_cd2 ((X i).property.reg _ hx))]
  simp only [lift_support,mixedDensity]

theorem mixedRadii_copies (hs : ContDiffAt ℝ 2 s x) (hk : k ≤ n) (R : ℝ) :
    mixedRadii (copies n k s (ell R)) x = sphericalSigma k s x / (n.choose k : ℝ) := by
  have hh (i : Fin n) : ContDiffAt ℝ 2 (copies n k s (ell R) i) x := by
    unfold copies
    split
    · exact hs
    · exact ell_cd2 R x
  have he : (fun i => Hess (lift (copies n k s (ell R) i)) x) =
      copies n k (Hess (lift s) x) (Hess w x) := by
    funext i
    by_cases hi : i.val < k
    · simp [copies,hi]
    · simp only [copies,ite_eq_right hi]
      change Hess (lift (support (model R))) x = _
      rw [lift_support,Hess_model]
  rw [mixedRadii_eq hh,he,sphericalSigma,sigma,area,mixedHess,md]
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  field_simp


end CapillaryLp

