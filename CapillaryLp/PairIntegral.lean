import CapillaryLp.Quadrant

/-! # The two radial variables in the lifting formula -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module Real
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {r s β : ℝ} {e j : ℕ} {f : ℝ × ℝ → ℝ≥0∞}


def density (j e : ℕ) (β : ℝ) : ℝ≥0∞ := ENNReal.ofReal (sin β ^ j * cos β ^ e)
def pairWeight (j e : ℕ) (f : ℝ × ℝ → ℝ≥0∞) (p : ℝ × ℝ) :=
  ENNReal.ofReal (p.1 ^ e) * (ENNReal.ofReal (p.2 ^ j) * f p)

theorem weighted_integral (hf : Measurable f) (j e : ℕ) :
    ∫⁻ b : Ray, ∫⁻ a : Ray, f (b,a) ∂Measure.volumeIoiPow j ∂Measure.volumeIoiPow e =
    ∫⁻ p in quadrant, pairWeight j e f p := by
  have hm : Measurable (pairWeight j e f) := by unfold pairWeight; fun_prop
  rw [Measure.volume_eq_prod,quadrant,setLIntegral_prod _ hm.aemeasurable]
  rw [TauCeti.lintegral_volumeIoiPow e (fun s =>
    ∫⁻ a : Ray, f (s,a) ∂Measure.volumeIoiPow j)]
  apply lintegral_congr
  intro b
  rw [TauCeti.lintegral_volumeIoiPow j (fun s => f (b,s)),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

theorem weighted_point (j e : ℕ) (f : ℝ × ℝ → ℝ≥0∞) {p : ℝ × ℝ}
    (hp : p ∈ Ioi (0 : ℝ) ×ˢ angles) :
    ENNReal.ofReal p.1 * pairWeight j e f (polarCoord.symm p) =
      density j e p.2 * (ENNReal.ofReal (p.1 ^ (j+e+1)) *
        f (p.1 * cos p.2,p.1 * sin p.2)) := by
  have hr : 0 < p.1 := hp.1
  have hs := angles_sin hp.2
  have hc := angles_cos hp.2
  change ENNReal.ofReal p.1 * (ENNReal.ofReal ((p.1 * cos p.2) ^ e) *
    (ENNReal.ofReal ((p.1 * sin p.2) ^ j) * f _)) = _
  unfold density
  rw [mul_pow,mul_pow,ENNReal.ofReal_mul (pow_nonneg hr.le _),
    ENNReal.ofReal_mul (pow_nonneg hr.le _),ENNReal.ofReal_mul (pow_nonneg hs.le _),
    pow_add,pow_add,pow_one,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  change _ * (_ * (_ * f (p.1 * cos p.2,p.1 * sin p.2))) = _
  ring

theorem pair_integral (hf : Measurable f) (j e : ℕ) :
    ∫⁻ b : Ray, ∫⁻ a : Ray, f (b,a) ∂Measure.volumeIoiPow j ∂Measure.volumeIoiPow e =
    ∫⁻ β in angles, density j e β * ∫⁻ t : Ray, f ((t:ℝ) * cos β,(t:ℝ) * sin β)
      ∂Measure.volumeIoiPow (j+e+1) := by
  rw [weighted_integral hf,quadrant_polar]
  let g (p : ℝ × ℝ) := density j e p.2 * (ENNReal.ofReal (p.1 ^ (j+e+1)) *
    f (p.1 * cos p.2,p.1 * sin p.2))
  have hg : Measurable g := by unfold g density; fun_prop
  have he : EqOn (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * pairWeight j e f (polarCoord.symm p))
      g (Ioi 0 ×ˢ angles) := fun _ hp => weighted_point _ _ _ hp
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod (show MeasurableSet angles from measurableSet_Ioo)) he,
    Measure.volume_eq_prod,setLIntegral_prod_symm g hg.aemeasurable]
  apply lintegral_congr
  intro β
  rw [TauCeti.lintegral_volumeIoiPow (j+e+1) (fun s => f (s * cos β,s * sin β)),
    ← lintegral_const_mul' (density j e β) _ ENNReal.ofReal_ne_top]

end CapillaryLp.Steiner
