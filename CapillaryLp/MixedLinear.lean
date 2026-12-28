import CapillaryLp.MixedIdentity
import CapillaryLp.KernelEnergy
import CapillaryLp.Perturb

/-! # The mixed area form with one variable argument -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

open MeasureTheory ConvexBody Matrix Function

variable {g : E n → ℝ} {k : ℕ}

variable {U W : E n → ℝ} {a : ℝ}

def mixedVariation (k : ℕ) (U W v : E n → ℝ) (x : E n) :=
  slot k (Hess U x) (Hess W x) (Hess v x)

theorem mixedVariation_left (hk : 1 ≤ k) (hkn : k ≤ n) (U W : E n → ℝ) :
    mixedVariation k U W U = mixedHess k U W :=
  funext fun _ => slot_left hk hkn _ _

theorem mixedVariation_add (hu : C2 R u) (hv : C2 R v) (t : ℝ) (hx : x ∈ disk n R) :
    mixedVariation k U W (u + t • v) x = mixedVariation k U W u x + t * mixedVariation k U W v x := by
  rw [mixedVariation,Hess_add (hu x hx) (show ContDiffAt ℝ 2 (t • v) x from
    contDiffAt_const.smul (hv x hx)),Hess_smul (hv x hx),map_add,map_smul]
  rfl

theorem slot_cons (k : ℕ) (A B C : Mat (n+1)) :
    slot (k+1) A B C = mixedDiscriminant (Fin.cons C (copies n k A B)) := by
  rw [slot_apply (by omega),copies_succ]
  refine congrArg mixedDiscriminant (funext fun i => ?_)
  cases i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [update_of_ne (show i.succ ≠ (⟨0,by omega⟩ : Fin (n+1)) from Fin.succ_ne_zero _)]
    simp

theorem mixedVariation_cons (k : ℕ) (U W v : Caps (n+1) R) :
    mixedVariation (k+1) U.val W.val v.val =
      mixedDensity (Fin.cons v (copies n k U W)) := by
  funext x
  rw [mixedVariation,slot_cons,mixedDensity,cons_map (fun f : Caps (n+1) R => Hess f.val x)]
  congr 2
  funext i
  by_cases h : i.val < k <;> simp [copies,h]

theorem mixedVariation_properties (hR : 0 < R) (hk : 1 ≤ k) (hkn : k ≤ n) (hU : Cap R U) (hW : Cap R W)
    (hu : Cap R u) (hv : Cap R v) (hp : Positive R u) (hq : Positive R v) :
    ContinuousOn (mixedVariation k U W u) (disk n R) ∧
    ContinuousOn (mixedVariation k U W v) (disk n R) ∧
    integralPair R u (mixedVariation k U W v) = integralPair R v (mixedVariation k U W u) ∧
    integralPair R u (mixedVariation k U W u) * integralPair R v (mixedVariation k U W v) ≤
      integralPair R u (mixedVariation k U W v) ^ 2 := by
  have hn : 0 < n := by omega
  cases n with
  | zero => omega
  | succ m =>
    cases k with
    | zero => omega
    | succ k =>
      let A : Caps (m+1) R := ⟨U,hU⟩
      let B : Caps (m+1) R := ⟨W,hW⟩
      let f : Caps (m+1) R := ⟨u,hu⟩
      let g : Caps (m+1) R := ⟨v,hv⟩
      have h1 : mixedVariation (k+1) U W u = _ := mixedVariation_cons k A B f
      have h2 : mixedVariation (k+1) U W v = _ := mixedVariation_cons k A B g
      rw [h1,h2]
      exact ⟨mixedDensity_cont _,mixedDensity_cont _,mixed_swap hR f g hp hq _,
        mixed_af hR f g hp hq _⟩


end CapillaryLp

