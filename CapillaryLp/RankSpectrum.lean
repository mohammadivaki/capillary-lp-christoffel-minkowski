import CapillaryLp.RankStrict

/-! # The Rayleigh minimum and the smallest eigenvalue of the raised tensor -/
noncomputable section

open Set Metric Filter Topology Matrix Unitary
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp

variable {n k : ℕ} {R d r : ℝ} {u f s : E n → ℝ} {x : E n}

private theorem eigen_lower_iff {A : Mat n} (ha : A.IsHermitian) (r : ℝ) :
    (∀ i, r ≤ ha.eigenvalues i) ↔ (A - r • (1 : Mat n)).PosSemidef := by
  have he : A - r • (1 : Mat n) = conjStarAlgAut ℝ _ ha.eigenvectorUnitary
      (diagonal (RCLike.ofReal ∘ ha.eigenvalues) - r • (1 : Mat n)) := by
    rw [map_sub,map_smul,map_one,← ha.spectral_theorem]
  rw [he,smul_one_eq_diagonal,diagonal_sub]
  simp [isUnit_coe.posSemidef_star_right_conjugate_iff,posSemidef_diagonal_iff]

open scoped MatrixOrder in
private theorem raised_lower_iff {A G : Mat n} (hg : G.PosDef) (r : ℝ) :
    (raised G A - r • (1 : Mat n)).PosSemidef ↔ (A - r • G).PosSemidef := by
  let S := CFC.sqrt G⁻¹
  have hs : S.IsHermitian := (CFC.sqrt_nonneg _).posSemidef.isHermitian
  have he : S * S = G⁻¹ := CFC.sqrt_mul_sqrt_self _ hg.inv.posSemidef.nonneg
  have hi : IsUnit S := (CFC.isUnit_sqrt_iff G⁻¹ hg.inv.posSemidef.nonneg).mpr hg.inv.isUnit
  have hh : S * G * S = 1 := by
    apply hi.mul_right_inj.mp
    rw [← mul_assoc,← mul_assoc,he,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg.det_pos.ne'),
      one_mul,mul_one]
  rw [← hi.posSemidef_star_left_conjugate_iff (x:=A - r • G),star_eq_conjTranspose,hs.eq,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,hh]
  rfl

theorem principal_radii_lower (hs : ContDiffAt ℝ 2 s x) (r : ℝ) :
    (∀ i, r ≤ (raised_symm (gMat x) (tauMat_symm hs)).eigenvalues i) ↔
      ∀ a, r * D2 w x a a ≤ D2 (lift s) x a a := by
  rw [eigen_lower_iff,raised_lower_iff (gMat_pos x)]
  have he (a : E n) : 0 ≤ form (tauMat s x - r • gMat x) a a ↔
      r * D2 w x a a ≤ D2 (lift s) x a a := by
    rw [form_sub,form_smul,gMat_eq,tauMat_eq hs,form_smul,form_smul,
      form_Hess (w_cd2 x),form_Hess (cd_lift hs),sub_nonneg,
      mul_left_comm r,mul_le_mul_iff_right₀ (inv_pos.mpr (w_pos x))]
  exact ⟨fun hp a => (he a).mp (form_nn hp a),fun hp =>
    psd_form ((tauMat_symm hs).sub ((gMat_pos x).isHermitian.smul (by exact star_trivial _)))
      fun a => (he a).mpr (hp a)⟩

/-- The least radius in the viscosity argument is the least element of the spectrum. -/
theorem RankEquation.leastRadius_eigen (h : RankEquation R k d f (lift s))
    (hx : x ∈ disk n R) (hs : ContDiffAt ℝ 2 s x) :
    IsLeast (Set.range (raised_symm (gMat x) (tauMat_symm hs)).eigenvalues)
      (leastRadius (lift s) x) := by
  let radii := (raised_symm (gMat x) (tauMat_symm hs)).eigenvalues
  have he (r : ℝ) : r ≤ leastRadius (lift s) x ↔ ∀ i, r ≤ radii i :=
    (h.leastRadius_lower hx).trans (principal_radii_lower hs r).symm
  have hn : 0 < n := (Nat.zero_le k).trans_lt h.dim
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ radii ⟨⟨0,hn⟩,Finset.mem_univ _⟩
  have hl := (he _).mp le_rfl
  refine ⟨⟨i,le_antisymm ((he _).mpr (fun j => hi j (Finset.mem_univ _))) (hl i)⟩,?_⟩
  rintro _ ⟨j,rfl⟩
  exact hl j

end CapillaryLp
