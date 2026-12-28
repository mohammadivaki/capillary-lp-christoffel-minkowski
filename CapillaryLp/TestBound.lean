import CapillaryLp.RankEstimate

/-! # A uniform constant in the inequality for lower tests -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise


variable {k : ℕ} {a b : E n} {d q θ : ℝ} {φ f s ψ : E n → ℝ}


/-- At contact the value and gradient are those of a directional Rayleigh quotient. -/
theorem RankEquation.contact_bound (h : RankEquation R k d f u) :
    ∃ B : ℝ, ∀ x ∈ disk n R, ∀ ψ a, LowerTest u ψ x a → ψ x + ‖gradient ψ x‖ ≤ B := by
  let S := disk n R ×ˢ sphere (0:E n) 1
  let W (p : E n × E n) := D2 w p.1 p.2 p.2
  let Q (p : E n × E n) := D2 u p.1 p.2 p.2 / W p
  let P (p : E n × E n) := act (fderiv ℝ (Hess u) p.1 p.2) p.2
  let T (p : E n × E n) := act (fderiv ℝ (Hess w) p.1 p.2) p.2
  let F (p : E n × E n) := Q p + ‖(W p)⁻¹ • (P p - Q p • T p)‖
  have hc : ContinuousOn F S := by
    intro p hp
    have hu := h.reg _ hp.1
    have ha : p.2 ≠ 0 := norm_pos_iff.mp
      (by rw [mem_sphere_zero_iff_norm.mp hp.2]; norm_num)
    have hw : ContinuousAt W p := cont_wPair continuousAt_fst continuousAt_snd
    have hn : W p ≠ 0 := (D2_w_pos _ ha).ne'
    have hq : ContinuousAt Q p :=
      ((((cd2_D2_cont (cd3_to2 (cd4_to3 hu))).comp continuousAt_fst).clm_apply
        continuousAt_snd).clm_apply continuousAt_snd).div hw hn
    have hi : ContinuousAt P p := cont_act
      (((cd2_D_cont (cd4_Hess hu)).comp continuousAt_fst).clm_apply continuousAt_snd)
      continuousAt_snd
    have hj : ContinuousAt T p := cont_act (cont_hwD continuousAt_fst continuousAt_snd)
      continuousAt_snd
    exact (hq.add (((hw.inv₀ hn).smul (hi.sub (hq.smul hj))).norm)).continuousWithinAt
  have hs : IsCompact S := (disk_compact n R).prod (isCompact_sphere _ _)
  obtain ⟨B,hB⟩ := hs.bddAbove_image hc
  refine ⟨B,fun x hx ψ a ht => ?_⟩
  have h₁ : F (x,a) ≤ B := hB ⟨(x,a),⟨hx,mem_sphere_zero_iff_norm.mpr ht.unit⟩,rfl⟩
  have hn : W (x,a) ≠ 0 := (D2_w_pos _ ht.ne).ne'
  have hq : Q (x,a) = ψ x := (div_eq_iff hn).mpr ht.contact
  have hi : P (x,a) = W (x,a) • gradient ψ x + ψ x • T (x,a) :=
    ht.third_bound (h.reg.c3 _ hx)
  unfold F at h₁
  rwa [hq,hi,add_sub_cancel_right,inv_smul_smul₀ hn] at h₁

theorem normalize_test {t : ℝ} (ht : 0 ≤ t) (v : E n) :
    ∃ s ∈ Icc (0:ℝ) 1, ∃ z ∈ disk n 1, t = (t + ‖v‖) * s ∧ v = (t + ‖v‖) • z := by
  rcases (add_nonneg ht (norm_nonneg v)).eq_or_lt with he|hr
  · have h₀ : t = 0 := by linarith [norm_nonneg v]
    have h₁ : v = 0 := norm_eq_zero.mp (by linarith)
    exact ⟨0,left_mem_Icc.mpr zero_le_one,0,zero_mem_disk n zero_le_one,by simp [h₀,h₁]⟩
  · let r := t + ‖v‖
    refine ⟨t/r,⟨div_nonneg ht hr.le,(div_le_one hr).mpr
      (le_add_of_nonneg_right (norm_nonneg _))⟩,r⁻¹ • v,?_,(mul_div_cancel₀ _ hr.ne').symm,
      (smul_inv_smul₀ hr.ne' _).symm⟩
    rw [mem_disk,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      inv_mul_le_iff₀ hr,mul_one]
    exact le_add_of_nonneg_left ht

def TestBound (R : ℝ) (k : ℕ) (u : E n → ℝ) (C : ℝ) :=
  ∀ x : E n, ‖x‖ < R → ∀ ψ a, LowerTest u ψ x a →
      lin k x (Hess u x) (Hess ψ x) ≤ C * (ψ x + ‖gradient ψ x‖)

theorem RankEquation.test_bound (h : RankEquation R k d f u) :
    ∃ C : ℝ, 0 ≤ C ∧ TestBound R k u C := by
  obtain ⟨B,hB⟩ := h.contact_bound
  let S := disk n R ×ˢ sphere (0:E n) 1 ×ˢ Icc (0:ℝ) B ×ˢ Icc (0:ℝ) 1 ×ˢ disk n 1
  let F (p : E n × E n × ℝ × ℝ × E n) :=
    rankCoeff k d f u p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
  have hc : ContinuousOn F S := by
    intro p hp
    have hn : p.2.1 ≠ 0 := norm_pos_iff.mp
      (by rw [mem_sphere_zero_iff_norm.mp hp.2.1]; norm_num)
    exact (h.cont_rankCoeff continuousAt_fst continuousAt_snd.fst continuousAt_snd.snd.fst
      continuousAt_snd.snd.snd.fst continuousAt_snd.snd.snd.snd hp.1 hn).continuousWithinAt
  have hs : IsCompact S := (disk_compact n R).prod ((isCompact_sphere _ _).prod
    (isCompact_Icc.prod (isCompact_Icc.prod (disk_compact n 1))))
  obtain ⟨C,hC⟩ := hs.bddAbove_image hc
  refine ⟨max C 0,le_max_right _ _,?_⟩
  intro x hx ψ a ht
  let r := ψ x + ‖gradient ψ x‖
  have hr : 0 ≤ r := add_nonneg ht.nonneg (norm_nonneg _)
  obtain ⟨t,ht',z,hz,he,hg⟩ := normalize_test ht.nonneg (gradient ψ x)
  have hm : (x,a,r,t,z) ∈ S :=
    ⟨mem_disk.mpr hx.le,mem_sphere_zero_iff_norm.mpr ht.unit,
      ⟨hr,hB _ (mem_disk.mpr hx.le) _ _ ht⟩,ht',hz⟩
  have hle : F (x,a,r,t,z) ≤ C := hC ⟨_,hm,rfl⟩
  exact (h.test_coeff hx ht he hg).trans
    (mul_le_mul_of_nonneg_right (hle.trans (le_max_left _ _)) hr)


end CapillaryLp

