import CapillaryLp.Orbit
import CapillaryLp.MixedDerivative

/-! # Evaluation and differentiation in the space of Robin solutions -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {s : Set (E n)}
  {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}

open Classical in
def evalJet (x : E n) : Solution n R α →L[ℝ] Fields n :=
  if hx : x ∈ disk n R then HolderSpace.evalCLM ⟨x,hx⟩ ∘L (space n R α).subtypeL else 0

def evalVal (x : E n) : Solution n R α →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ _ _ ∘L evalJet x
def evalFirst (x : E n) : Solution n R α →L[ℝ] Form n :=
  ContinuousLinearMap.fst ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L evalJet x
def evalSecond (x : E n) : Solution n R α →L[ℝ] Bil n :=
  ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _ ∘L evalJet x

theorem evalJet_eq (hR : 0 < R) (hx : x ∈ disk n R) (v : Solution n R α) :
    evalJet x v = (lift v x,fderiv ℝ (lift v) x,D2 (lift v) x) := by
  rw [evalJet,dite_eq_left hx]
  exact jet_at hR v ⟨x,hx⟩

theorem evalVal_eq (hR : 0 < R) (hx : x ∈ disk n R) (v : Solution n R α) :
    evalVal x v = lift v x := congrArg Prod.fst (evalJet_eq hR hx v)

theorem evalFirst_eq (hR : 0 < R) (hx : x ∈ disk n R) (v : Solution n R α) :
    evalFirst x v = fderiv ℝ (lift v) x := congrArg (fun z => z.2.1) (evalJet_eq hR hx v)

theorem evalSecond_eq (hR : 0 < R) (hx : x ∈ disk n R) (v : Solution n R α) :
    evalSecond x v = D2 (lift v) x := congrArg (fun z => z.2.2) (evalJet_eq hR hx v)

theorem mixed_first (hR : 0 < R) (hs : s ⊆ disk n R) (h : ContDiffAt ℝ ∞ U 0) :
    AllMixed s 1 (fun t x => fderiv ℝ (lift (U t)) x) := by
  have hc (z : Solution n R α) : ContDiffOn ℝ 1 (fun x => evalFirst x z) s :=
    ((lift_cd hR z).fderiv_right (m:=1) (by norm_num)).contDiffOn.congr
      (fun _ hx => evalFirst_eq hR (hs hx) _)
  apply AllMixed.ext (F:=fun t x => evalFirst x (U t))
  · exact fun d => Mixed.eval_family h hc
  · exact fun _ _ hx => (evalFirst_eq hR (hs hx) _).symm

theorem mixed_value (hR : 0 < R) (hs : s ⊆ disk n R) (h : ContDiffAt ℝ ∞ U 0)
    (hc : AllMixed s m (fun t x => fderiv ℝ (lift (U t)) x)) :
    AllMixed s (m+1) (fun t x => lift (U t) x) := by
  have hd (z : Solution n R α) (x : E n) (hx : x ∈ s) :
      HasFDerivWithinAt (fun y => evalVal y z) (evalFirst x z) s x := by
    rw [evalFirst_eq hR (hs hx)]
    exact ((lift_c2 hR z).diff (hs hx)).hasFDerivAt.hasFDerivWithinAt.congr
      (fun _ hy => evalVal_eq hR (hs hy) z) (evalVal_eq hR (hs hx) z)
  have he := hc.ext (G:=fun t x => evalFirst x (U t)) (fun _ _ hx => evalFirst_eq hR (hs hx) _)
  refine AllMixed.ext (F:=fun t x => evalVal x (U t)) (fun d => Mixed.upgrade h hd (he d)) ?_
  exact fun _ _ hx => (evalVal_eq hR (hs hx) _).symm

theorem mixed_second (hR : 0 < R) (hs : s ⊆ disk n R) (h : ContDiffAt ℝ ∞ U 0)
    (hc : AllMixed s m (fun t x => D2 (lift (U t)) x)) :
    AllMixed s (m+1) (fun t x => fderiv ℝ (lift (U t)) x) := by
  have hd (z : Solution n R α) (x : E n) (hx : x ∈ s) :
      HasFDerivWithinAt (fun y => evalFirst y z) (evalSecond x z) s x := by
    rw [evalSecond_eq hR (hs hx)]
    exact ((lift_c2 hR z).diffD (hs hx)).hasFDerivAt.hasFDerivWithinAt.congr
      (fun _ hy => evalFirst_eq hR (hs hy) z) (evalFirst_eq hR (hs hx) z)
  have he := hc.ext (G:=fun t x => evalSecond x (U t)) (fun _ _ hx => evalSecond_eq hR (hs hx) _)
  refine AllMixed.ext (F:=fun t x => evalFirst x (U t)) (fun d => Mixed.upgrade h hd (he d)) ?_
  exact fun _ _ hx => (evalFirst_eq hR (hs hx) _).symm

end CapillaryLp.DiskSpace

