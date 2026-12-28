import CapillaryLp.LLNKernelScale
import CapillaryLp.Diagonal
import CapillaryLp.Quadratic
import CapillaryLp.Touch

/-! # A weighted maximum principle with a positive Robin coefficient -/

noncomputable section

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

variable {n : ℕ} {R N : ℝ} {u v y h : E n → ℝ} {x a : E n}
    {A : E n → DualMat n} {β : E n → E n}

namespace Kernel

variable {l L d s C B : ℝ} {a₀ : DualMat n}

theorem dual_nonneg (hl : 0 < l) (ha : EllipticBounds l L a₀) {H : Mat n}
    (hh : H.PosSemidef) : 0 ≤ a₀ H := by
  obtain ⟨v,hv⟩ := psd_rank_sum hh
  rw [hv,map_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hi := ha.1 (WithLp.toLp 2 (v i))
  rw [principal_form] at hi
  exact (mul_nonneg hl.le (sq_nonneg _)).trans hi

theorem dual_one (hn : 2 ≤ n) (hl : 0 < l) (ha : EllipticBounds l L a₀) :
    l ≤ a₀ 1 := by
  let a : E n := e ⟨0,by omega⟩
  have he : ‖a‖ = 1 := by simp [a,e]
  have hp : (1 - CapillaryLp.outer a a).PosSemidef := by
    refine psd_form (Matrix.isHermitian_one.sub (outer_psd a).isHermitian) (fun v => ?_)
    rw [form_sub,form_one,outer_form,real_inner_self_eq_norm_sq,← sq,sub_nonneg]
    have hi := abs_real_inner_le_norm a v
    rw [he,one_mul] at hi
    simpa using pow_le_pow_left₀ (abs_nonneg _) hi 2
  have hb := dual_nonneg hl ha hp
  rw [map_sub,sub_nonneg] at hb
  have hi := ha.1 a
  rw [principal_form,he,one_pow,mul_one] at hi
  exact hi.trans hb

theorem weighted_lower (hn : 2 ≤ n) (hR : 0 < R) (hl : 0 < l)
    (hell : ∀ x ∈ disk n R, EllipticBounds l L (A x)) (hd : 0 < d)
    (hu : C2 R u) (hC : 0 < C) (hf : ∀ x ∈ disk n R, s * A x (Hess u x) < C * l)
    (hg : ∀ x, ‖x‖ = R → -B ≤ s * (fderiv ℝ u x (d • x) + u x))
    (hx : x ∈ disk n R) : -(B + d*C*R^2 + C*(R^2/2)) ≤ s * u x := by
  let v : E n → ℝ := s • u - C • quad
  have hs : C2 R (s • u) := fun _ hz => contDiffAt_const.smul (hu _ hz)
  have hc : C2 R (C • quad (n:=n)) := fun _ _ => contDiffAt_const.smul (quad_cd2 _)
  have hv : C2 R v := fun _ hz => (hs _ hz).sub (hc _ hz)
  obtain ⟨z,hz,hmin⟩ := (disk_compact n R).exists_isMinOn ⟨x,hx⟩ hv.cont
  have he : ‖z‖ = R := by
    refine (mem_disk.mp hz).eq_of_not_lt ?_
    intro h
    have hh := min_stationary hR (hv.diff hz) hz (fun _ hw => hmin hw)
      (fun he => (h.ne he).elim)
    have hpsd := min_psd hR (hv _ hz) hz hh (fun _ hw => hmin hw)
    have hpos := dual_nonneg hl (hell z hz) hpsd
    unfold v at hpos
    rw [Hess_sub (hs _ hz) (hc _ hz),Hess_smul (hu _ hz),Hess_smul (quad_cd2 z),
      quad_Hess,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,sub_nonneg] at hpos
    exact (hf z hz).not_ge ((mul_le_mul_of_nonneg_left (dual_one hn hl (hell z hz)) hC.le).trans hpos)
  have hrad := min_radial_nonpos (hv.diff hz) hz (fun _ hw => hmin hw)
  unfold v at hrad
  rw [fderiv_sub (hs.diff hz) (hc.diff hz),fderiv_const_smul (hu.diff hz),
    fderiv_const_smul (cd2_diff (quad_cd2 z))] at hrad
  change s * fderiv ℝ u z z - C * fderiv ℝ quad z z ≤ 0 at hrad
  have hq : fderiv ℝ quad z z = R^2 := by
    rw [← inner_gradient_left,quad_grad,id_eq,real_inner_self_eq_norm_sq,he]
  rw [hq] at hrad
  have hh := hg z he
  rw [map_smul,smul_eq_mul] at hh
  have hi : v z ≤ v x := hmin hx
  simp only [v,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,quad,real_inner_self_eq_norm_sq,he] at hi
  linarith only [hh,hi,mul_nonpos_of_nonneg_of_nonpos hd.le hrad,mul_nonneg hC.le (sq_nonneg ‖x‖)]

theorem bound_oblique {s : ℕ → ℝ} {A : ℕ → E n → DualMat n} {U : ℕ → E n → ℝ}
    (hn : 2 ≤ n) (hR : 0 < R) (hl : 0 < l)
    (hell : ∀ i x, x ∈ disk n R → EllipticBounds l L (A i x))
    (hd : 0 < d) (hs : ∀ i, 1 ≤ s i) (hu : ∀ i, C2 R (U i))
    (hf : Bound R s (principalTrace A U))
    (hg : ∃ B : ℝ, 0 < B ∧ ∀ i x, ‖x‖ = R →
      s i * ‖fderiv ℝ (U i) x (d • x) + U i x‖ ≤ B) :
    Bound R s U := by
  obtain ⟨M,hM,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  let C := (M+1)/l
  have hc : 0 < C := div_pos (by linarith) hl
  have hh : M < C*l := by unfold C; rw [div_mul_cancel₀ _ hl.ne']; linarith
  refine ⟨B + d*C*R^2 + C*(R^2/2),by positivity,fun i x hx => ?_⟩
  have hp := one_pos.trans_le (hs i)
  have h₁ (z : E n) (hz : z ∈ disk n R) : |s i * A i z (Hess (U i) z)| < C*l := by
    rw [abs_mul,abs_of_pos hp,← Real.norm_eq_abs]
    exact (hf i z hz).trans_lt hh
  have h₂ (z : E n) (hz : ‖z‖ = R) :
      |s i * (fderiv ℝ (U i) z (d • z) + U i z)| ≤ B := by
    rw [abs_mul,abs_of_pos hp,← Real.norm_eq_abs]
    exact hg i z hz
  rw [Real.norm_eq_abs,← abs_of_pos hp,← abs_mul,abs_le]
  refine ⟨weighted_lower hn hR hl (hell i) hd (hu i) hc
    (fun z hz => (abs_lt.mp (h₁ z hz)).2) (fun z hz => (abs_le.mp (h₂ z hz)).1) hx,?_⟩
  have hn' : C2 R (-U i) := fun _ hz => (hu i _ hz).neg
  have h₃ (z : E n) (hz : z ∈ disk n R) : s i * A i z (Hess (-U i) z) < C*l := by
    rw [← neg_one_smul ℝ (U i),Hess_smul (hu i z hz),neg_one_smul,map_neg,mul_neg]
    exact neg_lt.mp (abs_lt.mp (h₁ z hz)).1
  have h₄ (z : E n) (hz : ‖z‖ = R) : -B ≤ s i * (fderiv ℝ (-U i) z (d • z) + (-U i) z) := by
    rw [fderiv_neg,Pi.neg_apply]
    change -B ≤ s i * (-fderiv ℝ (U i) z (d • z) + -U i z)
    linarith only [(abs_le.mp (h₂ z hz)).2]
  have h := weighted_lower hn hR hl (hell i) hd hn' hc h₃ h₄ hx
  rwa [Pi.neg_apply,mul_neg,neg_le_neg_iff] at h

end Kernel

end CapillaryLp.DiskSpace.LLN
