import CapillaryLp.TraceSpherical

/-! # Uniform bounds for spherical derivatives on a compact family -/

noncomputable section

open Set Metric Filter Topology Matrix
open scoped RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.TraceEstimate

variable {n : ℕ} {u : E n → ℝ} {x : E n}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {s : Set (Y × E n)}
    {F : Y → E n → ℝ}

omit [NormedSpace ℝ Y] in
theorem continuous_contraction (hn : 1 ≤ n) {A : Y × E n → Mat n} (ha : ContinuousOn A s) :
    ContinuousOn (fun z => tr (gMat z.2) (A z)) s := by
  simp_rw [metric_trace hn]
  intro z hz
  have hw : ContinuousAt (fun z : Y × E n => Hess w z.2) z :=
    (cd4_Hess (w_cd4 z.2)).continuousAt.comp continuousAt_snd
  exact (w_smooth.continuous.continuousAt.comp continuousAt_snd).continuousWithinAt.mul
    ((tr_cd hn (Hess_w_pos z.2) (A z)).continuousAt.comp_continuousWithinAt (f:=fun y => (A y,Hess w y.2))
      ((ha z hz).prodMk_nhds hw.continuousWithinAt))

theorem pair_family (hn : 1 ≤ n) (hs : IsCompact s)
    (hf : ∀ z ∈ s, ContDiffAt ℝ 2 (Function.uncurry F) z) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ s, gradPair (F z.1) (F z.1) z.2 ≤ B^2 := by
  let L : (E n →L[ℝ] ℝ) ≃ₗᵢ[ℝ] E n := (InnerProductSpace.toDual ℝ _).symm
  have hg (z : Y × E n) (hz : z ∈ s) :
      ContinuousAt (fun y : Y × E n => gradient (F y.1) y.2) z :=
    L.continuous.continuousAt.comp (cd_partial (F:=F) (y₀:=z.1) (x:=z.2) (hf z hz)).continuousAt
  have ho : ContinuousOn
      (fun z : Y × E n => symOuter (gradient (F z.1) z.2) (gradient (F z.1) z.2)) s := by
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    have h (k : Fin n) : ContinuousOn (fun z : Y × E n => gradient (F z.1) z.2 k) s :=
      fun z hz => ((EuclideanSpace.proj k).continuous.continuousAt.comp (hg z hz)).continuousWithinAt
    exact ((h i).mul (h j)).add ((h i).mul (h j))
  have hc : ContinuousOn (fun z => gradPair (F z.1) (F z.1) z.2) s :=
    (continuous_contraction hn ho).div_const _
  obtain ⟨B,hB⟩ := hs.bddAbove_image hc
  refine ⟨max 1 B,zero_lt_one.trans_le (le_max_left _ _),fun z hz => ?_⟩
  exact (hB ⟨z,hz,rfl⟩).trans ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by norm_num)))

theorem laplace_family (hn : 1 ≤ n) (hs : IsCompact s)
    (hf : ∀ z ∈ s, ContDiffAt ℝ 2 (Function.uncurry F) z) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z ∈ s, -(n*D) ≤ laplace (F z.1) z.2 := by
  let G (z : Y × E n) := F z.1 ∘ recenter z.2
  have hg (z) (hz : z ∈ s) : ContDiffAt ℝ 2 (Function.uncurry G) (z,0) := by
    have hc : ContDiffAt ℝ 2 (Function.uncurry F) (z.1,recenter z.2 0) := by
      rw [recenter_zero]; exact hf z hz
    exact hc.comp (g:=Function.uncurry F) (z,0)
      (contDiffAt_fst.fst.prodMk (cd_recenter contDiffAt_fst.snd contDiffAt_snd (by simp)))
  have hh : ContinuousOn (fun z => covMatrix (F z.1) z.2) s := by
    apply ContinuousOn.congr ((matOf n).continuous.comp_continuousOn (family_D2 hg))
    intro z hz
    dsimp only [Function.comp_apply]
    rw [centered_matrix (family_slice (F:=F) (y₀:=z.1) (x:=z.2) (hf z hz))]
    rfl
  have hc : ContinuousOn (fun z => laplace (F z.1) z.2) s := continuous_contraction hn hh
  obtain ⟨D,hD⟩ := hs.bddAbove_image hc.neg
  refine ⟨max 0 D,le_max_left _ _,fun z hz => ?_⟩
  have he : -laplace (F z.1) z.2 ≤ D := hD ⟨z,hz,rfl⟩
  exact neg_le.mp (he.trans ((le_max_right _ _).trans
    (le_mul_of_one_le_left (le_max_left _ _) (by exact_mod_cast hn))))


theorem support_gradient_sq (hn : 1 ≤ n) (hu : ContDiffAt ℝ 2 u x) :
    gradPair (support u) (support u) x =
      ‖gradient u x‖^2 + height u x ^ 2 - support u x ^ 2 := by
  let v := gradient u x - height u x • x
  have hw := w_pos x
  have hd (b : E n) : w x * ⟪gradient (support u) x,b⟫ =
      ⟪gradient u x,b⟫ - ⟪x,b⟫ / w x ^ 2 * u x := by
    rw [inner_gradient_left,← centered_first (support_cd2 hu),support_deriv hu b,
      tilt_eq,inner_gradient_left]
    ring
  have he : act (Hess w x) v = gradient (support u) x := by
    apply ext_inner_right ℝ
    intro b
    apply mul_left_cancel₀ hw.ne'
    rw [hd,inner_act,form_Hess (w_cd2 x),D2_w]
    unfold v height
    rw [← inner_gradient_left,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_comm x (gradient u x)]
    field_simp
    rw [w_sq]
    ring
  have he' : act (Hess w x)⁻¹ (gradient (support u) x) = v := by
    rw [← he,← act_mul,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (Hess_w_pos x).det_pos.ne'),act_one]
  rw [gradPair,metric_trace hn,symOuter,map_add,tr_outer hn (Hess_w_pos x),he',mul_add,hd]
  unfold v height support
  rw [← inner_gradient_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    real_inner_comm x (gradient u x)]
  field_simp
  rw [w_sq]
  ring

theorem support_gradient_bound {R M C : ℝ} (hn : 1 ≤ n) (hR : 0 < R)
    (hu : Cap R u) (hx : x ∈ disk n R) (hv : u x ≤ M)
    (hg : ‖gradient u x‖ ≤ M/R) (hc : 2*M ≤ C) :
    gradPair (support u) (support u) x ≤ (C / (R / Real.sqrt (1+R^2)))^2 := by
  have hm' : 0 ≤ M := (mul_nonneg (norm_nonneg _) hR.le).trans ((le_div_iff₀ hR).mp hg)
  have hh : height u x ≤ C := by
    rw [height,← inner_gradient_left]
    have hi := (abs_le.mp (xy_estimate (gradient u x) x)).1
    linarith only [hi,hv,hc,(mul_le_mul_of_nonneg_left (mem_disk.mp hx)
      (norm_nonneg (gradient u x))).trans ((le_div_iff₀ hR).mp hg)]
  have he : (C / (R / Real.sqrt (1+R^2)))^2 = (C/R)^2 + C^2 := by
    rw [div_div_eq_mul_div,mul_div_right_comm,mul_pow,Real.sq_sqrt (by positivity)]
    field_simp
  rw [support_gradient_sq hn (hu.reg _ hx),he]
  refine (sub_le_self _ (sq_nonneg _)).trans (add_le_add ?_ ?_)
  · exact pow_le_pow_left₀ (norm_nonneg _) (hg.trans
      (div_le_div_of_nonneg_right (by linarith) hR.le)) 2
  exact pow_le_pow_left₀ (hu.height_nn hn hx) hh 2

end CapillaryLp.TraceEstimate
