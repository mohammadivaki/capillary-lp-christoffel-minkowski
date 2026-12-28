import CapillaryLp.ClosedAlgebra
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Integrals with a parameter on the closed ball -/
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


def intField (s : Set (E n)) (F : E n × E n → X) (x : E n) := ∫ y in s, F (x,y)

omit [NormedSpace ℝ X] in
theorem slice_integrable (hs : IsCompact s) (hF : Continuous F) (x : E n) :
    IntegrableOn (fun y => F (x,y)) s :=
  (hF.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hs

omit [NormedSpace ℝ Y] [NormedSpace ℝ Z] in
theorem integral_holds [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y}
    [IsFiniteMeasureOnCompacts μ] {L : Z × Y → X} {t : Set Y} {p : Set Z}
    (hs : IsCompact t) (hF : Continuous L)
    (hh : Holds α L (p ×ˢ t)) : Holds α (fun x => ∫ y in t, L (x,y) ∂μ) p := by
  have hi (x : Z) : IntegrableOn (fun y => L (x,y)) t μ :=
    (hF.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hs
  obtain ⟨K,hK⟩ := hh
  refine ⟨K * (μ.real t).toNNReal,HolderOnWith.of_dist_le (fun x hx z hz => ?_)⟩
  rw [dist_eq_norm,← integral_sub (hi x) (hi z),NNReal.coe_mul,
    Real.coe_toNNReal _ measureReal_nonneg,mul_right_comm]
  apply norm_setIntegral_le_of_norm_le_const (μ:=μ) (s:=t)
    (f:=fun y => L (x,y) - L (z,y)) hs.measure_lt_top
  intro y hy
  rw [← dist_eq_norm]
  simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using
    hK.dist_le (show (x,y) ∈ p ×ˢ t from ⟨hx,hy⟩) (show (z,y) ∈ p ×ˢ t from ⟨hz,hy⟩)

theorem intField_holds (hs : IsCompact s) (hF : Continuous F)
    (hh : Holds α F (disk n R ×ˢ s)) : Holds α (intField s F) (disk n R) :=
  integral_holds (μ:=volume) hs hF hh

def partialX (F : E n × E n → X) (z : E n × E n) :=
  (fderiv ℝ F z).comp (ContinuousLinearMap.inl ℝ (E n) (E n))

theorem partialX_apply (F : E n × E n → X) (x y b : E n) :
    partialX F (x,y) b = fderiv ℝ F (x,y) (b,0) := rfl

theorem partialX_eq (hF : Differentiable ℝ F) (x y : E n) :
    fderiv ℝ (fun z => F (z,y)) x = partialX F (x,y) :=
  ((hF _).hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))).fderiv

theorem partialX_cont (hF : ContDiff ℝ 1 F) : Continuous (partialX F) :=
  (hF.continuous_fderiv one_ne_zero).clm_comp continuous_const

theorem intField_D (hs : IsCompact s) (hF : ContDiff ℝ 1 F) (x : E n) :
    HasFDerivAt (intField s F) (intField s (partialX F) x) x := by
  have hd := hF.differentiable one_ne_zero
  have ht := hasFDerivAt_integral_of_continuousOn_fderiv (F:=fun x y => F (x,y))
    (μ:=volume) (𝕜:=ℝ) (x₀:=x) univ_mem hs hs.measurableSet hs.measure_lt_top.ne
    (Subset.refl s) hF.continuous.continuousOn
    (fun y _ => (hd.comp (differentiable_id.prodMk (differentiable_const y))).differentiableOn)
    (by simp_rw [partialX_eq hd]; exact (partialX_cont hF).continuousOn)
  simp_rw [partialX_eq hd] at ht
  exact ht

theorem intField_deriv (hs : IsCompact s) (hF : ContDiff ℝ 1 F) (x b : E n) :
    fderiv ℝ (intField s F) x b = ∫ y in s, fderiv ℝ F (x,y) (b,0) := by
  rw [(intField_D hs hF x).fderiv]
  exact ContinuousLinearMap.integral_apply (slice_integrable hs (partialX_cont hF) x) b


end CapillaryLp.DiskSpace

