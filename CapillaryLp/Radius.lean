import CapillaryLp.RimCompare

/-! # The extremal quotient of the two second fundamental forms -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

theorem norm_e (i : Fin n) : ‖e i‖ = 1 := by
  simp [e,PiLp.norm_single]

theorem cd2_D2_cont (hu : ContDiffAt ℝ 2 u x) : ContinuousAt (D2 u) x :=
  ((hu.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
    (by norm_num)).continuousAt

theorem C2.contPair (hu : C2 R u) :
    ContinuousOn (fun p : E n × E n => D2 u p.1 p.2 p.2)
      (disk n R ×ˢ sphere (0:E n) 1) := by
  intro p hp
  have hc : ContinuousAt (fun z : E n × E n => D2 u z.1) p :=
    (cd2_D2_cont (hu p.1 hp.1)).comp continuousAt_fst
  exact ((hc.clm_apply continuousAt_snd).clm_apply continuousAt_snd).continuousWithinAt

theorem bil_bound_unit {B C : Bil n} {A : ℝ} (h : ∀ b, ‖b‖ = 1 → B b b ≤ A * C b b)
    (b : E n) : B b b ≤ A * C b b := by
  by_cases hb : b = 0
  · simp [hb]
  have hb' := norm_pos_iff.mpr hb
  have hl := h (‖b‖⁻¹ • b) (by simp [hb])
  simp at hl
  field_simp at hl
  exact hl

theorem exists_maxRadius (hn : 0 < n) (hR : 0 < R) (hu : Cap R u) :
    ∃ A x a, MaxRadius R A u x a := by
  let S := disk n R ×ˢ sphere (0:E n) 1
  let q (p : E n × E n) := D2 u p.1 p.2 p.2 / D2 w p.1 p.2 p.2
  have hnz (p : E n × E n) (hp : p ∈ S) : p.2 ≠ 0 :=
    norm_pos_iff.mp (by simpa only [mem_sphere_zero_iff_norm.mp hp.2] using zero_lt_one)
  have hc : ContinuousOn q S := hu.reg.contPair.div (w_reg n R).contPair
    (fun p hp => (D2_w_pos _ (hnz p hp)).ne')
  have hs : S.Nonempty :=
    ⟨(0,e ⟨0,hn⟩),zero_mem_disk n hR.le,mem_sphere_zero_iff_norm.mpr (norm_e _)⟩
  have hsc : IsCompact S := (disk_compact n R).prod (isCompact_sphere (0 : E n) 1)
  obtain ⟨p,hp,hm⟩ := hsc.exists_isMaxOn hs hc
  have hw := D2_w_pos p.1 (hnz p hp)
  refine ⟨q p,p.1,p.2,div_pos (hu.pos _ hp.1 _ (hnz p hp)) hw,hp.1,
    mem_sphere_zero_iff_norm.mp hp.2,?_,(div_mul_cancel₀ _ hw.ne').symm⟩
  intro y hy
  apply bil_bound_unit
  intro b hb
  have he : (y,b) ∈ S := ⟨hy,mem_sphere_zero_iff_norm.mpr hb⟩
  have hle : q (y,b) ≤ q p := @hm (y,b) he
  have hw' : 0 < D2 w y b b := D2_w_pos y (hnz (y,b) he)
  exact (div_le_iff₀ hw').mp hle

theorem bil_norm_le {B : Bil n} {A : ℝ} (hA : 0 ≤ A) (hs : ∀ a b, B a b = B b a)
    (hl : ∀ a, 0 ≤ B a a) (hu : ∀ a, B a a ≤ A * ‖a‖^2) : ‖B‖ ≤ A := by
  have hp (a b : E n) : B a b ^ 2 ≤ A^2 * ‖a‖^2 * ‖b‖^2 := by
    have hc := hl ((A*‖b‖^2) • a - B a b • b)
    simp [hs b a] at hc
    rcases (mul_nonneg hA (sq_nonneg ‖b‖)).eq_or_lt with h|h
    · have ha' := hu a
      rcases mul_eq_zero.mp h.symm with rfl|hb
      · have hm := hu (a+b)
        simp [hs b a] at hm
        have hn := hl (a+b)
        simp [hs b a] at hn
        have he : B a b = 0 := by linarith only [hm,hn,ha',hl a,hl b,hu b]
        simp [he]
      · simp [(norm_eq_zero.mp (sq_eq_zero_iff.mp hb))]
    apply le_of_mul_le_mul_left _ h
    linarith only [hc,mul_le_mul_of_nonneg_left (hu a) (sq_nonneg (A*‖b‖^2)),
      mul_le_mul_of_nonneg_left (hu b) (sq_nonneg (B a b))]
  refine B.opNorm_le_bound hA fun a => (B a).opNorm_le_bound (by positivity) fun b => ?_
  rw [Real.norm_eq_abs]
  exact le_of_sq_le_sq (by rw [sq_abs,mul_pow,mul_pow]; exact hp a b) (by positivity)

theorem MaxRadius.norm_bound {A : ℝ} {a : E n} (hm : MaxRadius R A u x a)
    (hu : Cap R u) (hy : y ∈ disk n R) : ‖D2 u y‖ ≤ A := by
  apply bil_norm_le hm.pos.le (hu.reg.symm hy)
  · intro b
    rw [← form_Hess (hu.reg _ hy)]
    exact form_nn (hu.Hess_posDef hy).posSemidef b
  · exact fun b => (hm.bound _ hy b).trans (mul_le_mul_of_nonneg_left (w_upper y b) hm.pos.le)

end CapillaryLp

