import CapillaryLp.ParameterIntegral

/-! # Integral operators with a moving argument -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open MeasureTheory

variable {s : Set (E n)} {F : E n × E n → X} {G : E n × E n → E n}

variable {K : E n × E n → X →L[ℝ] ℝ}

def integrand (K : E n × E n → X →L[ℝ] ℝ) (G : E n × E n → E n)
    (f : E n → X) (p : E n × E n) := K p (f (G p))

theorem integrand_holds (hr : RangeCondition R α) (hs : IsCompact s)
    (hK : ContDiff ℝ ∞ K) (hG : ContDiff ℝ ∞ G) (hm : MapsTo G (disk n R ×ˢ s) (disk n R))
    (hf : Holds α f (disk n R)) : Holds α (integrand K G f) (disk n R ×ˢ s) := by
  have hc := (disk_compact n R).prod hs
  have hk : Holds α K (disk n R ×ˢ s) :=
    holds_c1 hr.high.le hc (fun _ _ => hK.contDiffAt.of_le (by simp))
  obtain ⟨_,hg⟩ := compact_lipschitz hc (f:=G) (fun _ _ => hG.contDiffAt.of_le (by simp))
  exact (hk.prod (hf.pre hg hm)).comp (g:=fun z => z.1 z.2) hr.low hc
    (fun _ _ => contDiffAt_fst.clm_apply contDiffAt_snd)

def diffKernel (K : E n × E n → X →L[ℝ] ℝ) (b : E n) (p : E n × E n) :=
  fderiv ℝ K p (b,0)

def diffArg (K : E n × E n → X →L[ℝ] ℝ) (G : E n × E n → E n) (b : E n)
    (p : E n × E n) := (K p).comp (ContinuousLinearMap.apply ℝ X (fderiv ℝ G p (b,0)))

theorem diffKernel_cd (hK : ContDiff ℝ ∞ K) (b : E n) : ContDiff ℝ ∞ (diffKernel K b) :=
  (hK.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem diffArg_cd (hK : ContDiff ℝ ∞ K) (hG : ContDiff ℝ ∞ G) (b : E n) :
    ContDiff ℝ ∞ (diffArg K G b) :=
  hK.clm_comp ((ContinuousLinearMap.apply ℝ X).contDiff.comp
    ((hG.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const))

theorem integrand_deriv (hK : ContDiff ℝ ∞ K) (hG : ContDiff ℝ ∞ G)
    (hf : ContDiff ℝ 1 f) (b : E n) (p : E n × E n) :
    fderiv ℝ (integrand K G f) p (b,0) =
      integrand (diffArg K G b) G (fderiv ℝ f) p + integrand (diffKernel K b) G f p := by
  have hd := (hf.differentiable one_ne_zero (G p)).comp p (hG.differentiable (by simp) _)
  change fderiv ℝ (fun z => K z ((f ∘ G) z)) p (b,0) = _
  rw [fderiv_clm_apply (hK.differentiable (by simp) p) hd,
    fderiv_comp _ (hf.differentiable one_ne_zero (G p)) (hG.differentiable (by simp) _)]
  rfl

theorem integrand_diff (hs : IsCompact s) (hK : ContDiff ℝ ∞ K) (hG : ContDiff ℝ ∞ G)
    (hf : ContDiff ℝ 1 f) (b x : E n) :
    fderiv ℝ (intField s (integrand K G f)) x b =
      intField s (integrand (diffArg K G b) G (fderiv ℝ f)) x +
        intField s (integrand (diffKernel K b) G f) x := by
  have hc : ContDiff ℝ 1 (integrand K G f) :=
    (hK.of_le (by simp)).clm_apply (hf.comp (hG.of_le (by simp)))
  have ht := slice_integrable hs ((diffArg_cd hK hG b).continuous.clm_apply
    ((hf.continuous_fderiv one_ne_zero).comp hG.continuous)) x
  have hb := slice_integrable hs ((diffKernel_cd hK b).continuous.clm_apply
    (hf.continuous.comp hG.continuous)) x
  rw [intField_deriv hs hc]
  simp_rw [integrand_deriv hK hG hf]
  exact integral_add ht hb

theorem integrand_regular (hr : RangeCondition R α) (hs : IsCompact s)
    (hK : ContDiff ℝ ∞ K) (hG : ContDiff ℝ ∞ G) (hm : MapsTo G (disk n R ×ˢ s) (disk n R))
    (hf : Regular R α m f) (hc : ContDiff ℝ m f) :
    Regular R α m (intField s (integrand K G f)) := by
  induction m generalizing X with
  | zero =>
    exact intField_holds hs (hK.continuous.clm_apply (hc.continuous.comp hG.continuous))
      (integrand_holds hr hs hK hG hm hf.holds)
  | succ m ih =>
    have h₁ : ContDiff ℝ 1 f := hc.of_le (by norm_cast; omega)
    have h₂ : ContDiff ℝ 1 (integrand K G f) :=
      (hK.of_le (by simp)).clm_apply (h₁.comp (hG.of_le (by simp)))
    refine ⟨intField_holds hs h₂.continuous (integrand_holds hr hs hK hG hm hf.holds),
      fderiv ℝ (intField s (integrand K G f)),?_,
      fun x _ => (intField_D hs h₂ x).differentiableAt.hasFDerivAt.hasFDerivWithinAt⟩
    refine Regular.clm hr.high.le (fun b => ?_)
    have hd := ih (diffArg_cd hK hG b) (hf.diff hr.pos (fun _ _ => h₁.differentiable one_ne_zero _))
      (hc.fderiv_right (by simp))
    have hp := ih (diffKernel_cd hK b) hf.down (hc.of_le (by simp))
    exact (hd.add hp).congr fun x _ => (integrand_diff hs hK hG h₁ b x).symm


end CapillaryLp.DiskSpace

