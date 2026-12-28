import CapillaryLp.Ratio

/-! # Comparison with a dilate of the model cap, Lemma 3.3 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {k : ℕ} {l t p q θ : ℝ} {φ : E n → ℝ}

theorem Hess_sub (hu : ContDiffAt ℝ 2 u x) (hv : ContDiffAt ℝ 2 v x) :
    Hess (u-v) x = Hess u x - Hess v x := by
  have hn : ContDiffAt ℝ 2 ((-1:ℝ) • v) x := contDiffAt_const.smul hv
  rw [sub_eq_add_neg,← neg_one_smul ℝ v,Hess_add hu hn,Hess_smul hv,neg_one_smul,sub_eq_add_neg]

theorem Cap.robin_sub (hu : Cap R u) (hv : Cap R v) : Robin R (u-v) := by
  intro x hx
  have hx' := mem_disk.mpr hx.le
  rw [fderiv_sub (hu.reg.diff hx') (hv.reg.diff hx')]
  simp [hu.robin _ hx,hv.robin _ hx]

theorem hessian_contact (hR : 0 < R) (hu : Cap R u) (hv : Cap R v)
    (hx : x ∈ disk n R) (hm : ∀ y ∈ disk n R, u y ≤ v y) (he : u x = v x) :
    (Hess v x - Hess u x).PosSemidef := by
  have hd := (hv.reg x hx).sub (hu.reg x hx)
  have he' : (v-u) x = 0 := sub_eq_zero.mpr he.symm
  have hm' : ∀ y ∈ disk n R, (v-u) x ≤ (v-u) y :=
    fun y hy => he'.le.trans (sub_nonneg.mpr (hm y hy))
  rw [← Hess_sub (hv.reg x hx) (hu.reg x hx)]
  exact min_psd hR hd hx (min_stationary_robin hR (cd2_diff hd) hx
    (hv.robin_sub hu) hm' he'.ge) hm'

theorem model_contact (hR : 0 < R) (hu : Cap R u) (hk : k ≤ n) (ht : 0 < t)
    (hx : x ∈ disk n R) (hm : ∀ y ∈ disk n R, u y ≤ t * model R y)
    (he : u x = t * model R x) : sigma k u x ≤ (n.choose k:ℝ) * t^k := by
  have hv := model_cap n R
  have h := hessian_contact hR hu (hv.smul ht) hx hm he
  rw [Hess_smul (hv.reg _ hx),Hess_model] at h
  have hl := md_mono_left (hu.Hess_posDef hx).posSemidef (Hess_w_pos x).posSemidef h k
  rw [md_smul _ hk,md_self] at hl
  rw [sigma,div_le_iff₀ (Hess_w_pos x).det_pos,mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (by positivity)

theorem ell_bound (hθ : Acute θ) (x : E n) :
    1 - Real.cos θ ≤ ell (Real.tan θ) x := by
  rw [ell,support,model_angle hθ.cos_pos,le_div_iff₀ (w_pos x)]
  nlinarith only [mul_le_mul_of_nonneg_left (one_le_w x) hθ.cos_pos.le]

theorem cos_lt_one (hθ : Acute θ) : Real.cos θ < 1 := by
  have he := model_pos hθ.tan_pos (0 : E 1)
  rw [model_angle hθ.cos_pos] at he
  simpa [w_formula,sub_pos] using he

theorem ratio_touch (hR : 0 < R) (hu : Cap R u) (hp : Positive R u) (hk : k ≤ n) :
    ∃ x ∈ disk n R, 0 < ratio R u x ∧ sigma k u x ≤ (n.choose k:ℝ) * ratio R u x^k := by
  have hc : ContinuousOn (ratio R u) (disk n R) :=
    fun _ hx => (ratio_cd2 hR (hu.reg _ hx)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,hm⟩ := (disk_compact n R).exists_isMaxOn ⟨_,zero_mem_disk n hR.le⟩ hc
  have ht : 0 < ratio R u x := div_pos (support_pos hp _ hx) (ell_pos hR _)
  refine ⟨x,hx,ht,model_contact hR hu hk ht hx ?_ ?_⟩
  · intro y hy
    exact (div_le_iff₀ (model_pos hR y)).mp (by rw [← ratio_eq]; exact hm hy)
  · rw [ratio_eq,div_mul_cancel₀ _ (model_pos hR x).ne']

theorem lemma_3_3 (hθ : Acute θ) (hk : k ≤ n) (hpk : p < k+1)
    (hl : 0 < l) (hl' : l ≤ 1) (hq : q ≤ p) (hu : Solves (Real.tan θ) k q φ u)
    (hφ : ∀ x ∈ disk n (Real.tan θ), l ≤ φ x) :
    ∃ x ∈ disk n (Real.tan θ),
      (l / (n.choose k:ℝ)) ^ (1 / (k+1-p:ℝ)) *
        (1 - Real.cos θ) ^ ((k:ℝ) / (k+1-p:ℝ)) ≤ support u x := by
  obtain ⟨x,hx,ht,hσ⟩ := ratio_touch hθ.tan_pos hu.cap hu.pos hk
  let c := 1 - Real.cos θ
  let C := (n.choose k:ℝ)
  let d := l / C * c^k
  have hc : 0 < c := sub_pos.mpr (cos_lt_one hθ)
  have hc' : c ≤ 1 := sub_le_self _ hθ.cos_pos.le
  have hC : 1 ≤ C := by unfold C; exact_mod_cast Nat.choose_pos hk
  have hC' := zero_lt_one.trans_le hC
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ 1 := (mul_le_of_le_one_left (pow_nonneg hc.le k)
    ((div_le_one hC').mpr (hl'.trans hC))).trans (pow_le_one₀ hc.le hc')
  have hs := support_pos hu.pos _ hx
  have hratio : ratio (Real.tan θ) u x * c ≤ support u x :=
    (mul_le_mul_of_nonneg_left (ell_bound hθ x) ht.le).trans_eq (congrFun (ratio_mul hθ.tan_pos u) x)
  rw [hu.eqn x hx] at hσ
  have h : d * support u x^(q-1) ≤ support u x^k := by
    refine le_trans ?_ (pow_le_pow_left₀ (mul_pos ht hc).le hratio k)
    rw [mul_pow]
    unfold d
    have hu' := (mul_le_mul_of_nonneg_left (hφ x hx)
      (Real.rpow_pos_of_pos hs (q-1)).le).trans hσ
    change support u x ^ (q-1) * l ≤ C * ratio (Real.tan θ) u x^k at hu'
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hC']
    linarith only [mul_le_mul_of_nonneg_right hu' (pow_nonneg hc.le k)]
  have he := scale_lower (show q-1 ≤ p-1 by linarith) (show p-1 < k by linarith) hs hd h
  rw [min_eq_right (Real.rpow_le_one hd.le hd' (by exact inv_nonneg.mpr (by linarith))),
    show (k:ℝ)-(p-1) = k+1-p by ring] at he
  refine ⟨x,hx,le_trans (le_of_eq ?_) he⟩
  unfold d C
  rw [Real.mul_rpow (by positivity) (pow_nonneg hc.le _),one_div,← Real.rpow_natCast_mul hc.le,
    div_eq_mul_inv (k:ℝ) (k+1-p)]


end CapillaryLp

