import CapillaryLp.StereoTarget
import CapillaryLp.MixedJets

/-! # The even space with homogeneous oblique data in Lemma 6.1 -/

noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace.LLN

open Wide HolderModel

variable {n : ℕ} {θ : ℝ} {α : ℝ≥0}
    (M : HolderModel n (Real.tan θ) α 2 ℝ) (N : HolderModel n (radius θ) α 2 ℝ)

theorem inward_oblique (hθ : Acute θ) (z : Rim n (radius θ)) :
    ⟪-stereoOblique θ z.val,-outward (radius θ) z.val⟫ = 1 / (1 + Real.cos θ) := by
  rw [inner_neg_neg,stereoOblique_inner (of_acute hθ) z.property]

/-- M in the notation of Lemma 6.1, with the inward vector field. -/
def inwardRobin (z : Rim n (radius θ)) : N.Even →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ (-stereoOblique θ z)) ∘L
    (N.gradAt ⟨z,mem_disk.mpr z.property.le⟩) + Real.cot θ • N.atRim z

theorem inwardRobin_apply (z : Rim n (radius θ)) (v : N.Even) :
    inwardRobin N z v = -(N.gradient v z (stereoOblique θ z)) + Real.cot θ * N.function v z := by
  simp [inwardRobin,gradAt_apply,atRim_apply]

def obliqueSpace : Submodule ℝ N.Even :=
  ⨅ z : Rim n (radius θ), LinearMap.ker (inwardRobin N z).toLinearMap

theorem mem_oblique (v : N.Even) :
    v ∈ obliqueSpace N ↔ ∀ z : Rim n (radius θ), inwardRobin N z v = 0 := by
  simp [obliqueSpace,Submodule.mem_iInf]

theorem oblique_closed : IsClosed (obliqueSpace N : Set N.Even) := by
  rw [show (obliqueSpace N : Set N.Even) = ⋂ z : Rim n (radius θ),
    {v | inwardRobin N z v = 0} by ext; simp [mem_oblique]]
  exact isClosed_iInter fun z => isClosed_eq (inwardRobin N z).continuous continuous_const

instance : CompleteSpace ↥(obliqueSpace N) := (oblique_closed N).completeSpace_coe

variable (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α)

theorem oblique_iff (v : M.Even) {s : E n → ℝ} (hs : C2 (Real.tan θ) s)
    (he : EqOn (M.function v) s (disk n (Real.tan θ))) :
    stereoPull M N hθ hr.low hr.high.le v ∈ obliqueSpace N ↔
      Robin (Real.tan θ) (CapillaryLp.lift s) := by
  have he' (z : Rim n (radius θ)) : inwardRobin N z (stereoPull M N hθ hr.low hr.high.le v) = 0 ↔
      fderiv ℝ (CapillaryLp.lift s) (inverseChangeChart z) (inverseChangeChart z) =
        CapillaryLp.lift s (inverseChangeChart z) := by
    have hz := mem_disk.mpr (inverseChangeChart_rim hθ z.property).le
    rw [inwardRobin_apply,stereoPull_mu M N hθ hr.low hr.high.le (by decide) v z.property,
      stereoPull_apply M N hθ hr.low hr.high.le v (mem_disk.mpr z.property.le),
      M.grad_eq hr.pos (by decide) he hs hz,he hz,← mu_iff hr.pos (hs.diff hz),
      show Real.cot θ = (Real.tan θ)⁻¹ by
        rw [Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]]
    constructor <;> intro h <;> linarith
  rw [mem_oblique]
  constructor
  · intro h x hx
    have hi := (he' ⟨changeChart x,changeChart_rim hθ hx⟩).mp (h _)
    simpa only [inverseChangeChart_changeChart] using hi
  exact fun h z => (he' z).mpr (h _ (inverseChangeChart_rim hθ z.property))

end CapillaryLp.DiskSpace.LLN
