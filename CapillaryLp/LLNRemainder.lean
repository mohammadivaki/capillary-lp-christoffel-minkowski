import CapillaryLp.LLNShift
import CapillaryLp.LLNFormulaUniform
import CapillaryLp.LLNInterior

/-! # Cancellation of the fourth and third derivatives in the three equations -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open Wide HolderModel
open CapillaryLp.LLN

variable {ι : Type} {n k : ℕ} {θ δ c C p q r t : ℝ} {α : ℝ≥0}
    {M : HolderModel n (Real.tan θ) α 4 ℝ} {N : HolderModel n (Real.tan θ) α 2 ℝ}
    {H : HolderModel n (Real.tan θ) α 3 ℝ} {O : Operators M N k}
    {U : HolderModel n (radius θ) α 4 ℝ} {V : HolderModel n (radius θ) α 2 ℝ}
    {W : HolderModel n (radius θ) α 3 ℝ} {G : HolderModel n (radius θ) α 0 ℝ}
    {L : HolderModel n (radius θ) α 1 ℝ}
    {D : Input V W →L[ℝ] Output G L} {Q : M.Even → U.Even →L[ℝ] Output G L}
    {φ u v : E n → ℝ} {F : FamilySystem O H p φ}

def principalPart (F : FamilySystem O H p φ) (hθ : Acute θ)
    (D : Input V W →L[ℝ] Output G L) (Q : M.Even → U.Even →L[ℝ] Output G L)
    (s : M.Even) : Output G L :=
  chartJ O H hθ D (O.S s,F.boundary s) - chartP O hθ Q s s

def boundaryExpr (θ : ℝ) (u : E n → ℝ) (x : E n) :=
  fderiv ℝ u x (stereoOblique θ x) - Real.cot θ * u x

theorem boundaryExpr_c2 (hu : C4 (radius θ) u) : C2 (radius θ) (boundaryExpr θ u) :=
  fun _ hz => (((hu _ hz).fderiv_right (m:=2) (by norm_num)).clm_apply
    (((stereoOblique_smooth n θ).of_le (by simp)).contDiffAt)).sub
      (contDiffAt_const.mul (hu.c3.c2 _ hz))

section
variable (F : FamilySystem O H p φ) (hθ : Acute θ)

def transfer (O : Operators M N k) (U : HolderModel n (radius θ) α 4 ℝ)
    (hθ : Acute θ) := stereoPull M U hθ O.range.low O.range.high.le

variable {s : M.Even}

theorem transfer_eq (he : EqOn (U.function (transfer O U hθ s)) u (disk n (radius θ))) :
    EqOn (M.function s) (u ∘ changeChart) (disk n (Real.tan θ)) :=
  fun _ hx => (stereoPull_changeChart M U hθ O.range.low O.range.high.le s hx).symm.trans
    (he (changeChart_region hθ hx))

theorem transfer_interior (V : HolderModel n (radius θ) α 2 ℝ)
    (hu : C4 (radius θ) u)
    (he : EqOn (U.function (transfer O U hθ s)) u (disk n (radius θ))) :
    EqOn (V.function (stereoPull N V hθ O.range.low O.range.high.le (O.S s)))
      (jetInterior k u) (disk n (radius θ)) := by
  intro z hz
  rw [stereoPull_apply N V hθ O.range.low O.range.high.le _ hz]
  exact interior_value O hθ hu.c3.c2 (transfer_eq hθ he) hz

theorem transfer_boundary (W : HolderModel n (radius θ) α 3 ℝ)
    (hu : C4 (radius θ) u)
    (he : EqOn (U.function (transfer O U hθ s)) u (disk n (radius θ))) (x : Rim n (radius θ)) :
    W.boundaryAt x (stereoTrace H W hθ O.range.low O.range.high.le (F.boundary s)) =
      boundaryExpr θ u x := by
  rw [stereoTrace_robin hθ O.range.low O.range.high.le U W F s x]
  have hx := mem_disk.mpr x.2.le
  change U.gradient (transfer O U hθ s) x (stereoOblique θ x) -
    Real.cot θ * U.function (transfer O U hθ s) x = _
  rw [U.grad_eq (radius_pos (of_acute hθ)) (by decide) he hu.c3.c2 hx,he hx]
  rfl

variable (hD : IsJ D) (hQ : FrozenFamily O hθ C c δ t Q)
include hD hQ

theorem principal_first (hs : s ∈ closure (O.domain C c δ)) (hu : C4 (radius θ) u)
    (he : EqOn (U.function (transfer O U hθ s)) u (disk n (radius θ))) :
    EqOn (G.function (principalPart F hθ D Q s).1)
      (S₁ (jetInterior k u) - P₁ (A O s) t u) (disk n (radius θ)) := by
  intro z hz
  let y := stereoPull N V hθ O.range.low O.range.high.le (O.S s)
  let h := stereoTrace H W hθ O.range.low O.range.high.le (F.boundary s)
  let a := transfer O U hθ s
  change G.function ((D (y,h)).1 - (Q s a).1) z = _
  rw [← G.atPoint_apply ⟨z,hz⟩,map_sub,G.atPoint_apply,G.atPoint_apply]
  exact congrArg₂ (· - ·)
    (hD.first y h _ (jetInterior_c2 hθ hu k) (transfer_interior hθ V hu he) hz)
    ((hQ.formula s hs).first a u hu he hz)

theorem principal_edge (hs : s ∈ closure (O.domain C c δ)) (hu : C4 (radius θ) u)
    (he : EqOn (U.function (transfer O U hθ s)) u (disk n (radius θ))) (x : Rim n (radius θ)) :
    edge (principalPart F hθ D Q s) x =
      (S₂ (radius θ) (jetInterior k u) x - P₂ (radius θ) (A O s) u x,
       T (radius θ) (boundaryExpr θ u) x - P₃ (radius θ) (stereoOblique θ) t u x) := by
  let y := stereoPull N V hθ O.range.low O.range.high.le (O.S s)
  let h := stereoTrace H W hθ O.range.low O.range.high.le (F.boundary s)
  let a := transfer O U hθ s
  have hh : edge (D (y,h)) x =
      (S₂ (radius θ) (jetInterior k u) x,T (radius θ) (boundaryExpr θ u) x) :=
    Prod.ext (hD.second y h _ (jetInterior_c2 hθ hu k) (transfer_interior hθ V hu he) x)
      (hD.third y h _ (boundaryExpr_c2 hu) (transfer_boundary F hθ W hu he) x)
  have hv : edge (principalPart F hθ D Q s) x = edge (D (y,h)) x - edge (Q s a) x := by
    change edge (D (y,h) - Q s a) x = _
    simp [edge]
  rw [hv,hh,(hQ.formula s hs).boundary a u hu he x]
  rfl

end

end CapillaryLp.DiskSpace.LLN
