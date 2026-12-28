import CapillaryLp.Orbit

/-! # Infinitesimal rotations of the ball -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {b c : E n}

def skew (b c : E n) : End n :=
  (innerSL ℝ b).smulRight c - (innerSL ℝ c).smulRight b

theorem skew_apply (b c x : E n) : skew b c x = ⟪b,x⟫ • c - ⟪c,x⟫ • b := rfl

def turn (b c : E n) (t : ℝ) : End n :=
  mirror (b + (t/2) • c) ∘L mirror b

theorem turn_zero (hb : ‖b‖ = 1) (c : E n) : turn b c 0 = eye n := by
  ext1 a
  have hn := norm_pos_iff.mp (by rw [hb]; norm_num : 0 < ‖b‖)
  simp [turn,mirror_inv hn,eye]

theorem turn_cd (hb : ‖b‖ = 1) (c : E n) : ContDiffAt ℝ ∞ (turn b c) 0 := by
  have hn : b + ((0:ℝ)/2) • c ≠ 0 := by
    simpa using norm_pos_iff.mp (by rw [hb]; norm_num : 0 < ‖b‖)
  have hc : ContDiff ℝ ∞ (fun t : ℝ => b + (t/2) • c) := by fun_prop
  have hm : ContDiffAt ℝ ∞ (fun t : ℝ => mirror (b + (t/2) • c)) 0 :=
    (mirror_cd hn).comp (f:=fun t : ℝ => b + (t/2) • c) 0 hc.contDiffAt
  exact hm.clm_comp (contDiffAt_const (c:=mirror b))

theorem turn_near (hb : ‖b‖ = 1) (c : E n) : ∀ᶠ t in 𝓝 0, Ortho (turn b c t) := by
  have hn := norm_pos_iff.mp (by rw [hb]; norm_num : 0 < ‖b‖)
  have hc : Continuous (fun t : ℝ => b + (t/2) • c) := by fun_prop
  filter_upwards [hc.continuousAt.eventually_ne (by simpa using hn)] with t ht
  exact Ortho.comp (mirror_inner ht) (mirror_inner hn)

theorem turn_deriv (hb : ‖b‖ = 1) (c x : E n) :
    HasDerivAt (fun t => turn b c t x) (skew b c x) 0 := by
  let f (t : ℝ) := b + (t/2) • c
  let z := mirror b x
  have he : f 0 = b := by simp [f]
  have hf : HasDerivAt f ((1/2:ℝ) • c) 0 :=
    (((hasDerivAt_id' (0:ℝ)).div_const 2).smul_const c).const_add b
  have hn : ⟪f 0,f 0⟫ ≠ 0 := by simp [he,hb]
  have hd := ((hasDerivAt_const (0:ℝ) (2:ℝ)).div (hf.inner ℝ hf) hn).mul
    (hf.inner ℝ (hasDerivAt_const (0:ℝ) z))
  have hi := (hasDerivAt_const (0:ℝ) z).sub (hd.smul hf)
  apply (hi.congr_of_eventuallyEq (f₁:=fun t => turn b c t x) ?_).congr_deriv
  · simp only [Pi.mul_apply,Pi.div_apply,he,z,skew_apply,mirror_apply,inner_sub_right,real_inner_smul_right,
      real_inner_smul_left,real_inner_self_eq_norm_sq,hb,inner_zero_right,real_inner_comm b c]
    module
  · exact Eventually.of_forall fun t => by
      simp only [turn,ContinuousLinearMap.comp_apply,mirror_apply,z,f,real_inner_self_eq_norm_sq,
        Pi.sub_apply]
      rfl

end CapillaryLp.DiskSpace

