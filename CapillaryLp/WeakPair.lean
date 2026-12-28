import CapillaryLp.SignedPair

/-! # The mixed-volume inequality at a convex limit -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

open Matrix
open scoped Matrix.Norms.Elementwise

open MeasureTheory
variable {k : ℕ} {u v w b : E n → ℝ}

theorem continuous_pair (R : ℝ) {f g : ℝ → E n → ℝ}
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g)) :
    Continuous (fun t => integralPair R (f t) (g t)) :=
  continuous_parametric_integral_of_continuous (f:=fun t x => f t x * g t x)
    (hf.mul hg) (disk_compact n R)

theorem Hess_global (hu : ContDiff ℝ 2 u) : Continuous (Hess u) := by
  have hc : Continuous (D2 u) := continuous_iff_continuousAt.mpr fun _ => cd2_D2_cont hu.contDiffAt
  exact ((matOf n).continuous.comp hc).congr fun x => matOf_Hess u x

theorem limit_pair {f g m l : ℝ → E n → ℝ} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) (hm : Continuous (Function.uncurry m))
    (hl : Continuous (Function.uncurry l))
    (hp : ∀ t, 0 < t →
      integralPair R (f t) (l t) = integralPair R (g t) (m t) ∧
      integralPair R (f t) (m t) * integralPair R (g t) (l t) ≤ integralPair R (f t) (l t)^2) :
    integralPair R (f 0) (l 0) = integralPair R (g 0) (m 0) ∧
    integralPair R (f 0) (m 0) * integralPair R (g 0) (l 0) ≤ integralPair R (f 0) (l 0)^2 := by
  have hs : IsClosed {t |
      integralPair R (f t) (l t) = integralPair R (g t) (m t) ∧
      integralPair R (f t) (m t) * integralPair R (g t) (l t) ≤ integralPair R (f t) (l t)^2} :=
    (isClosed_eq (continuous_pair R hf hl) (continuous_pair R hg hm)).inter
      (isClosed_le ((continuous_pair R hf hm).mul (continuous_pair R hg hl))
        ((continuous_pair R hf hl).pow 2))
  exact closure_minimal (s:=Ioi (0:ℝ)) (fun t ht => hp t ht) hs (by simp)

theorem weak_pair (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : ContDiff ℝ 2 u) (hp : Positive R u) (hr : Robin R u)
    (hu' : ∀ x ∈ disk n R, ∀ b, 0 ≤ D2 u x b b)
    (hw : Cap R w) (hc : ContDiff ℝ 2 w) (hv : ContDiff ℝ 2 v) (hv' : Robin R v) :
    integralPair R u (mixedVariation k u w v) = integralPair R v (mixedHess k u w) ∧
    integralPair R u (mixedHess k u w) * integralPair R v (mixedVariation k u w v) ≤
      integralPair R u (mixedVariation k u w v) ^ 2 := by
  let f (t : ℝ) := u + t • parabola R
  have hb : ContDiff ℝ 2 (parabola (n:=n) R) :=
    ((quad_smooth n).of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).add contDiff_const
  have hd : Continuous (Function.uncurry f) :=
    (hu.continuous.comp continuous_snd).add (continuous_fst.smul (hb.continuous.comp continuous_snd))
  have hh : Continuous (fun p : ℝ × E n => Hess (f p.1) p.2) := by
    refine ((Hess_global hu |>.comp continuous_snd).add
      (continuous_fst.smul ((Hess_global hb).comp continuous_snd))).congr ?_
    intro p
    simp only [f]
    rw [Hess_add hu.contDiffAt (show ContDiffAt ℝ 2 (p.1 • parabola R) p.2 from
      contDiffAt_const.smul hb.contDiffAt),Hess_smul hb.contDiffAt]
    rfl
  have hw' := (Hess_global hc).comp (continuous_snd (X:=ℝ))
  have hm : Continuous (Function.uncurry (fun t => mixedHess k (f t) w)) :=
    continuousOn_univ.mp (md_cont hh.continuousOn hw'.continuousOn k)
  have hl : Continuous (Function.uncurry (fun t => mixedVariation k (f t) w v)) :=
    continuousOn_univ.mp (slot_cont (by omega) k hh.continuousOn hw'.continuousOn
      ((Hess_global hv).comp continuous_snd).continuousOn)
  have hg : Continuous (Function.uncurry (fun _ : ℝ => v)) := hv.continuous.comp continuous_snd
  have he (t : ℝ) (ht : 0 < t) : Cap R (f t) ∧ Positive R (f t) := by
    have H := (parabola_cap n R).smul ht
    refine ⟨⟨fun _ hx => hu.contDiffAt.add (H.reg _ hx),?_,?_⟩,?_⟩
    · intro x hx a ha
      rw [show f t = u + t • parabola R from rfl,D2_add hu.contDiffAt (H.reg x hx)]
      exact add_pos_of_nonneg_of_pos (hu' _ hx _) (H.pos _ hx a ha)
    · intro x hx
      rw [show f t = u + t • parabola R from rfl,fderiv_add (cd2_diff hu.contDiffAt)
        (H.reg.diff (mem_disk.mpr hx.le))]
      exact congrArg₂ (· + ·) (hr x hx) (H.robin x hx)
    · exact fun x hx => add_pos (hp _ hx) (mul_pos ht (parabola_pos _ hR _ hx))
  simpa only [f,zero_smul,add_zero] using limit_pair hd hg hm hl (fun t ht =>
    signed_pair hR hk hkn (he t ht).1 (he t ht).2 hw (fun _ _ => hv.contDiffAt) hv')

end CapillaryLp.DiskSpace

