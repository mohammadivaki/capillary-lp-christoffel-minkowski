import CapillaryLp.Mixed
import CapillaryLp.Permutation
import Mathlib.Analysis.Matrix.Order

/-! # Elementary symmetric functions for a pair of forms -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped MatrixOrder

variable {k : ℕ} {A B : Mat n}

theorem md_rev (A B : Mat n) (hk : k ≤ n) : md k A B = md (n-k) B A :=
  copies_rev mixedDiscriminant_comp_perm k hk A B

theorem md_smul_right (hk : k ≤ n) (A B : Mat n) (t : ℝ) :
    md k A (t • B) = t^(n-k) * md k A B := by
  rw [md_rev _ _ hk,md_smul _ (Nat.sub_le _ _),← md_rev _ _ hk]

/-- Matrix of the raised form in an orthonormal frame for B. -/
def raised (B A : Mat n) := CFC.sqrt B⁻¹ * A * CFC.sqrt B⁻¹

theorem raised_symm (B : Mat n) (ha : A.IsHermitian) : (raised B A).IsHermitian := by
  have hs := (CFC.sqrt_nonneg B⁻¹).posSemidef.isHermitian
  rw [raised,IsHermitian,conjTranspose_mul,conjTranspose_mul,ha.eq,hs.eq,mul_assoc]

theorem raised_charpoly (hb : B.PosDef) (A : Mat n) :
    (raised B A).charpoly = (B⁻¹ * A).charpoly := by
  rw [raised,charpoly_mul_comm,← mul_assoc,CFC.sqrt_mul_sqrt_self _ hb.inv.posSemidef.nonneg]

theorem raised_eval (hb : B.PosDef) (A : Mat n) (t : ℝ) :
    (raised B A).charpoly.eval t = B.det⁻¹ * (-A + t • B).det := by
  have h : scalar (Fin n) t - B⁻¹ * A = B⁻¹ * (-A + t • B) := by
    rw [Matrix.mul_add,Matrix.mul_neg,Matrix.mul_smul,Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hb.det_pos.ne'),scalar_apply,smul_one_eq_diagonal,sub_eq_neg_add]
  rw [raised_charpoly hb,eval_charpoly,h,det_mul,det_nonsing_inv,Ring.inverse_eq_inv]

theorem raised_coeff (hb : B.PosDef) (A : Mat n) (hk : k ≤ n) :
    (raised B A).charpoly.coeff k = B.det⁻¹ * ((n.choose k : ℝ) * md k B (-A)) := by
  let p := (raised B A).charpoly
  have he (t : ℝ) (_ : 0 < t) :
      ∑ j ∈ Finset.range (n+1), p.coeff j * t^j =
      ∑ j ∈ Finset.range (n+1), B.det⁻¹ * ((n.choose j : ℝ) * md j B (-A)) * t^j := by
    have hn : p.natDegree = n := by simp [p,charpoly_natDegree_eq_dim]
    have h := congrArg (Polynomial.eval t) (p.as_sum_range_C_mul_X_pow)
    simp only [hn,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X] at h
    rw [← h,show p = (raised B A).charpoly from rfl,raised_eval hb,det_binomial,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
  exact coeff_unique he hk

theorem raised_esymm (hb : B.PosDef) (ha : A.IsHermitian) (hk : k ≤ n) :
    eigenEsymm (raised B A) (raised_symm B ha) k = (n.choose k : ℝ) * md k A B / B.det := by
  rw [eigenEsymm_eq_neg_one_pow_mul_coeff_charpoly _ _ hk,raised_coeff hb _ (Nat.sub_le _ _),
    Nat.choose_symm hk,← md_rev _ _ hk,show -A = (-1:ℝ) • A by simp,md_smul k hk]
  have h : (-1:ℝ)^k * (-1:ℝ)^k = 1 := by rw [← mul_pow]; simp
  rw [div_eq_mul_inv]
  calc
    _ = ((-1:ℝ)^k * (-1:ℝ)^k) * ((n.choose k : ℝ) * md k A B * B.det⁻¹) := by ring
    _ = _ := by rw [h,one_mul]

theorem raised_esymm_one (ha : A.IsHermitian) (hk : k ≤ n) :
    eigenEsymm A ha k = (n.choose k : ℝ) * md k A 1 := by
  have h := raised_esymm (Matrix.PosDef.one (n := Fin n) (R := ℝ)) ha hk
  simpa [raised] using h


end CapillaryLp

