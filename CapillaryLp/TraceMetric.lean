import CapillaryLp.MatrixAction
import CapillaryLp.Diagonal
import CapillaryLp.PathRhs

/-! # The trace of the tensor of principal radii in an affine chart -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n k : ℕ} {R c : ℝ} {u : E n → ℝ} {x y : E n} {H P Q Y : Mat n}


def tr (P : Mat n) : Mat n →L[ℝ] ℝ := ((n:ℝ) / P.det) • slot 1 P P

theorem slot_one (hn : 1 ≤ n) (H P Y : Mat n) : slot 1 H P Y = md 1 Y P := by
  rw [slot_apply hn,md]
  refine congrArg mixedDiscriminant (funext fun i => ?_)
  by_cases hi : i = ⟨0,hn⟩
  · simp [hi,copies]
  rw [Function.update_of_ne hi]
  have hi' : ¬ i.val < 1 := fun h => hi (Fin.ext (by simp; omega))
  simp [copies,hi']

theorem tr_eq (hn : 1 ≤ n) (P H : Mat n) : tr P H = n * md 1 H P / P.det := by
  change ((n:ℝ) / P.det) * slot 1 P P H = _
  rw [slot_one hn]
  ring

theorem tr_Hess (hn : 1 ≤ n) (u : E n → ℝ) (x : E n) :
    tr (Hess w x) (Hess u x) = sigma 1 u x := by
  rw [tr_eq hn,sigma,Nat.choose_one_right]
  rfl

theorem tr_self (hn : 1 ≤ n) (hp : P.PosDef) : tr P P = n := by
  rw [tr_eq hn,md_self,mul_div_cancel_right₀ _ hp.det_pos.ne']

theorem tr_mono (hp : P.PosDef) (hh : (H - Y).PosSemidef) : tr P Y ≤ tr P H := by
  have := hp.det_pos
  change ((n:ℝ) / P.det) * slot 1 P P Y ≤ ((n:ℝ) / P.det) * slot 1 P P H
  exact mul_le_mul_of_nonneg_left (slot_mono hp.posSemidef hp.posSemidef hh 1) (by positivity)

theorem symm_form (hh : H.IsHermitian) (a b : E n) : form H a b = form H b a := by
  simpa only [star_trivial] using! hh.star_dotProduct_mulVec_comm b.ofLp a.ofLp

theorem tr_outer (hn : 1 ≤ n) (hp : P.PosDef) (x : E n) :
    tr P (outer x x) = ⟪x, act P⁻¹ x⟫ := by
  have he := md_outer (Nat.le_refl n) hp.isHermitian hp.isHermitian (act P⁻¹ x) x
  rw [← act_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),act_one,
    symOuter,map_add,Nat.sub_self,Nat.cast_zero,zero_mul,add_zero,md_self] at he
  have hs : slot n P P (outer x x) = slot 1 P P (outer x x) := by
    rw [slot_apply hn,slot_apply hn,copies_self,copies_self]
  rw [hs,slot_one hn] at he
  rw [tr_eq hn,div_eq_iff hp.det_pos.ne']
  linarith only [he]

theorem tr_metric (hn : 1 ≤ n) (hp : P.PosDef) (hq : Q.PosDef)
    (hh : H.PosSemidef) (hc : 0 < c) (hle : (c • P - Q).PosSemidef) :
    tr P H ≤ c * tr Q H := by
  have he (b : E n) : tr P (outer b b) ≤ c * tr Q (outer b b) := by
    rw [tr_outer hn hp,tr_outer hn hq]
    let a := act P⁻¹ b
    let d := act Q⁻¹ b
    have ha : act P a = b := by
      unfold a
      rw [← act_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),act_one]
    have hd : act Q d = b := by
      unfold d
      rw [← act_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hq.det_pos.ne'),act_one]
    have h₁ := form_nn hle a
    rw [form_sub,form_smul,← inner_act,ha] at h₁
    have h₂ := form_nn hq.posSemidef (a - c • d)
    have h₃ : act Q (a - c • d) = act Q a - c • b := by
      rw [← hd]
      simp only [act,WithLp.ofLp_sub,WithLp.ofLp_smul,mulVec_sub,mulVec_smul,WithLp.toLp_sub,WithLp.toLp_smul]
    have h₄ : ⟪act Q a,d⟫ = ⟪b,a⟫ := by
      rw [inner_act,symm_form hq.isHermitian,← inner_act,hd]
    rw [← inner_act,h₃,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_smul_right,real_inner_smul_left,h₄,inner_act] at h₂
    change ⟪b,a⟫ ≤ c * ⟪b,d⟫
    apply le_of_mul_le_mul_left _ hc
    linarith only [h₁,h₂]
  obtain ⟨v,hv⟩ := psd_rank_sum hh
  rw [hv,map_sum,map_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => he (WithLp.toLp 2 (v i))

theorem form_le_tr (hn : 1 ≤ n) (hp : P.PosDef) (hh : H.PosSemidef) (a : E n) :
    form H a a ≤ tr P H * form P a a := by
  have he (b : E n) : form (outer b b) a a ≤ tr P (outer b b) * form P a a := by
    rw [outer_form,tr_outer hn hp]
    let d := act P⁻¹ b
    have hd : act P d = b := by
      unfold d
      rw [← act_mul,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne'),act_one]
    by_cases ha : a = 0
    · simp [ha,form]
    have hf : 0 < form P a a := by
      simpa only [form,star_trivial] using hp.dotProduct_mulVec_pos (show a.ofLp ≠ 0 by simpa)
    have h := form_nn hp.posSemidef (form P a a • d - ⟪b,a⟫ • a)
    have hg : act P (form P a a • d - ⟪b,a⟫ • a) = form P a a • b - ⟪b,a⟫ • act P a := by
      rw [← hd]
      simp only [act,WithLp.ofLp_sub,WithLp.ofLp_smul,mulVec_sub,mulVec_smul,WithLp.toLp_sub,WithLp.toLp_smul]
    have hi : ⟪act P a,d⟫ = ⟪b,a⟫ := by
      rw [inner_act,symm_form hp.isHermitian,← inner_act,hd]
    rw [← inner_act,hg] at h
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,hi,
      inner_act] at h
    change _ ≤ ⟪b,d⟫ * _
    apply le_of_mul_le_mul_left _ hf
    linarith only [h]
  obtain ⟨v,hv⟩ := psd_rank_sum hh
  change evalForm a a H ≤ _
  rw [hv,map_sum,map_sum,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => he (WithLp.toLp 2 (v i))

end CapillaryLp.TraceEstimate
