import CapillaryLp.LLNPull
import CapillaryLp.FourthIso

/-! # The even Hölder data in stereographic coordinates -/

noncomputable section

open Set
open scoped NNReal

namespace CapillaryLp.DiskSpace.LLN

open Wide

variable {n : ℕ} {θ : ℝ} {α : ℝ≥0}

theorem stereoTarget {k : ℕ} (hk : k ≤ n) (G : HolderModel n (radius θ) α 0 ℝ) (hθ : Acute θ)
    (hr : RangeCondition (Real.tan θ) α) :
    ∃ J : Target n (Real.tan θ) α ≃L[ℝ] G.Even, ∀ v, EqOn (G.function (J v))
      ((fun x => sigmaFactor k x * raw v.val x) ∘ inverseChangeChart) (disk n (radius θ)) := by
  let M := HolderModel.build n (Real.tan θ) α 0 ℝ
  obtain ⟨A,hA⟩ := M.multiply hr (u:=sigmaFactor k) (fun _ _ => (sigmaFactor_cd n k).contDiffAt)
    (fun x _ => sigmaFactor_pos hk x) (fun x _ => by simp [sigmaFactor])
  refine ⟨A.trans (stereoPull M G hθ hr.low hr.high.le),fun v z hz => ?_⟩
  exact (stereoPull_apply M G hθ hr.low hr.high.le (A v) hz).trans
    (hA v (inverseChangeChart_region hθ hz))

end CapillaryLp.DiskSpace.LLN
