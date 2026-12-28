import CapillaryLp.MixedCross

/-! # Elimination of the variation of the principal vector -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {k : ℕ} {H P Y Z : Mat n} {a b : E n}

theorem form_symm (hh : H.IsHermitian) (a b : E n) : form H a b = form H b a := by
  simpa only [star_trivial] using! hh.star_dotProduct_mulVec_comm b.ofLp a.ofLp

theorem act_adjoint (hh : H.IsHermitian) (a b : E n) : ⟪act H a,b⟫ = ⟪a,act H b⟫ := by
  rw [real_inner_comm (act H b) a,inner_act,inner_act,form_symm hh]

theorem symOuter_form (a b x y : E n) :
    form (symOuter a b) x y = ⟪b,x⟫ * ⟪a,y⟫ + ⟪a,x⟫ * ⟪b,y⟫ := by
  rw [symOuter,form_add,outer_form,outer_form]

theorem conjugate_symm (hh : H.IsHermitian) (hy : Y.IsHermitian) :
    (Y * H * Y).IsHermitian := by
  rw [IsHermitian,conjTranspose_mul,conjTranspose_mul,hy.eq,hh.eq,Matrix.mul_assoc]

theorem schur_form (hh : H.PosDef) (hy : Y.IsHermitian) (v g : E n) :
    let w := -(act H⁻¹ (act Y v))
    form H w w = form (Y * H⁻¹ * Y) v v ∧
    form Y v w = -form (Y * H⁻¹ * Y) v v ∧
    ⟪g,w⟫ = -⟪act Y (act H⁻¹ g),v⟫ := by
  let z := act H⁻¹ (act Y v)
  have he : act H (-z) = -act Y v := by
    change action n H (-z) = -act Y v
    rw [map_neg]
    exact congrArg Neg.neg (act_inv hh (act Y v))
  have hd : form (Y * H⁻¹ * Y) v v = ⟪act Y v,z⟫ := by
    rw [← inner_act,act_mul,act_mul,act_adjoint hy,real_inner_comm]
  change form H (-z) (-z) = _ ∧ form Y v (-z) = _ ∧ ⟪g,-z⟫ = _
  rw [hd,← inner_act,he,inner_neg_left,inner_neg_right,neg_neg,← inner_act,inner_neg_right,
    inner_neg_right,act_adjoint hy (act H⁻¹ g) v,act_adjoint hh.inv.isHermitian]
  exact ⟨rfl,rfl,rfl⟩

theorem schur_order {C : Mat n} {p g : E n} (hh : H.PosDef)
    (hy : Y.IsHermitian) (hc : C.IsHermitian)
    (h : ∀ v w : E n, 0 ≤ form C v v + 4 * (form Y v w + ⟪p,v⟫ * ⟪g,w⟫) + 2 * form H w w) :
    (C - (2:ℝ) • (Y * H⁻¹ * Y) -
      (2:ℝ) • symOuter p (act Y (act H⁻¹ g))).PosSemidef := by
  apply psd_form
  · have h1 := conjugate_symm hh.inv.isHermitian hy
    have h2 := symOuter_symm p (act Y (act H⁻¹ g))
    simpa [two_smul] using (hc.sub (h1.add h1)).sub (h2.add h2)
  intro v
  obtain ⟨h1,h2,h3⟩ := schur_form hh hy v g
  have he := h v (-(act H⁻¹ (act Y v)))
  rw [h1,h2,h3] at he
  rw [form_sub,form_sub,form_smul,form_smul,symOuter_form]
  linarith only [he]

theorem lin_schur {C : Mat n} {g : E n} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hh : H.PosDef) (hy : Y.IsHermitian) (hc : C.IsHermitian)
    {t : ℝ} (ha : act H a = t • act (Hess w x) a) (hz : act Y a = 0)
    (h : ∀ v w' : E n, 0 ≤ form C v v + 4 * (form Y v w' +
      ⟪act (Hess w x) a,v⟫ * ⟪g,w'⟫) + 2 * form H w' w') :
    2 * lin k x H (Y * H⁻¹ * Y) ≤ lin k x H C := by
  have hp := scaledSigma_pos hkn hh x
  have he : ⟪act Y (act H⁻¹ g),a⟫ = 0 := by rw [act_adjoint hy,hz,inner_zero_right]
  have hl := lin_nn hk hkn hh.posSemidef hp (schur_order hh hy hc h)
  rw [map_sub,map_sub,map_smul,map_smul,lin_cross hk hkn hh.isHermitian hp ha he,
    smul_eq_mul,smul_eq_mul,mul_zero,sub_zero] at hl
  exact sub_nonneg.mp hl

end CapillaryLp

