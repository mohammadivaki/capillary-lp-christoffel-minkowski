import CapillaryLp.Spectrum

/-! # Simultaneous congruence of two symmetric matrices -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped MatrixOrder

variable {H Y : Mat n}

theorem symmetric_frame (h : Y.IsHermitian) :
    ∃ U : Mat n, ∃ d : Fin n → ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ Y = U * diagonal d * Uᵀ := by
  let U := h.eigenvectorUnitary
  have he : (U : Mat n)ᵀ = star (U : Mat n) :=
    (conjTranspose_eq_transpose_of_trivial _).symm
  refine ⟨U,h.eigenvalues,?_,?_,?_⟩
  · rw [he]; exact Unitary.coe_mul_star_self U
  · rw [he]; exact Unitary.coe_star_mul_self U
  · rw [he]
    simpa [Unitary.conjStarAlgAut_apply,U,Function.comp_def] using h.spectral_theorem

theorem simultaneous (hh : H.PosDef) (hy : Y.IsHermitian) :
    ∃ J : Mat n, ∃ d : Fin n → ℝ,
      H = J * Jᵀ ∧ Y = J * diagonal d * Jᵀ ∧
        Y * H⁻¹ * Y = J * diagonal (fun i => (d i)^2) * Jᵀ := by
  let S := CFC.sqrt H
  have hS : S.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have ht : Sᵀ = S := hS.isSymm
  have h2 : S * S = H := CFC.sqrt_mul_sqrt_self H hh.posSemidef.nonneg
  have hu : IsUnit S.det := by
    have hu : IsUnit (S.det * S.det) := by
      rw [← det_mul,h2]
      exact isUnit_iff_ne_zero.mpr hh.det_pos.ne'
    exact isUnit_of_mul_isUnit_left hu
  have hm : (S⁻¹ * Y * S⁻¹).IsHermitian := by
    rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,hS.inv.eq,hy.eq,Matrix.mul_assoc]
  obtain ⟨U,d,hl,hr,he⟩ := symmetric_frame hm
  let J := S * U
  have h0 : J * Jᵀ = H := by
    rw [show J = S * U from rfl,transpose_mul,ht,← Matrix.mul_assoc,Matrix.mul_assoc S U,
      hl,Matrix.mul_one,h2]
  have h1 : J * diagonal d * Jᵀ = Y := by
    calc
      _ = S * (U * diagonal d * Uᵀ) * S := by
        unfold J
        rw [transpose_mul,ht]
        simp only [Matrix.mul_assoc]
      _ = Y := by
        rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,
          Matrix.one_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
  have h3 : Jᵀ * H⁻¹ * J = 1 := by
    calc
      _ = Uᵀ * (S * S⁻¹) * (S⁻¹ * S) * U := by
        unfold J
        rw [← h2,transpose_mul,ht,Matrix.mul_inv_rev]
        simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hu,Matrix.nonsing_inv_mul _ hu,
        Matrix.mul_one,Matrix.mul_one,hr]
  refine ⟨J,d,h0.symm,h1.symm,?_⟩
  rw [← h1]
  calc
    _ = J * diagonal d * (Jᵀ * H⁻¹ * J) * diagonal d * Jᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [h3,Matrix.mul_one,Matrix.mul_assoc J,diagonal_mul_diagonal]
      simp only [pow_two]

theorem congr_diag_sum (J : Mat n) (d : Fin n → ℝ) :
    J * diagonal d * Jᵀ =
    ∑ i, d i • vecMulVec (fun j => J j i) (fun j => J j i) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul]
  ring

theorem psd_rank_sum (hh : H.PosSemidef) :
    ∃ v : Fin n → Fin n → ℝ, H = ∑ i, vecMulVec (v i) (v i) := by
  let S := CFC.sqrt H
  have ht : Sᵀ = S := (CFC.sqrt_nonneg H).posSemidef.isHermitian.isSymm
  have h2 : S * S = H := CFC.sqrt_mul_sqrt_self H hh.nonneg
  refine ⟨fun i j => S j i,?_⟩
  simpa [diagonal_one,ht,h2] using congr_diag_sum S (fun _ => 1)

end CapillaryLp

