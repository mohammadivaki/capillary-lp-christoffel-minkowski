import CapillaryLp.OrbitFamily
import CapillaryLp.Turn

/-! # The angular derivative as a family in the solution space -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {s : Set (E n)}
  {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}

variable {b c : E n}

def twist (O : X → End n) (b c : E n) (p : X × ℝ) : End n :=
  O p.1 ∘L turn b c p.2

theorem Motion.twist (h : Motion O) (hb : ‖b‖ = 1) (c : E n) :
    Motion (DiskSpace.twist O b c) := by
  refine ⟨?_,?_,?_⟩
  · have hc : ContDiffAt ℝ ∞ (fun p : X × ℝ => O p.1) 0 :=
      h.smooth.comp (f:=Prod.fst) _ contDiffAt_fst
    have hd : ContDiffAt ℝ ∞ (fun p : X × ℝ => turn b c p.2) 0 :=
      (turn_cd hb c).comp (f:=@Prod.snd X ℝ) (g:=turn b c) (0:X × ℝ) contDiffAt_snd
    exact hc.clm_comp hd
  · simp [DiskSpace.twist,h.base,turn_zero hb,eye]
  · have hf : Tendsto (@Prod.fst X ℝ) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
    have hs : Tendsto (@Prod.snd X ℝ) (𝓝 0) (𝓝 0) := continuous_snd.tendsto 0
    filter_upwards [hf.eventually h.orthogonal,hs.eventually (turn_near hb c)] with p hp hq
    exact hp.comp hq

def tangent (V : X × ℝ → Solution n R α) (t : X) : Solution n R α :=
  fderiv ℝ V (t,0) (0,1)

theorem OrbitFamily.tangent_value (h : OrbitFamily u O U) (hR : 0 < R)
    {V : X × ℝ → Solution n R α} (hb : ‖b‖ = 1)
    (hv : OrbitFamily u (twist O b c) V) :
    ∀ᶠ t in 𝓝 0, ∀ x ∈ disk n R,
      lift (tangent V t) x = fderiv ℝ (lift (U t)) x (skew b c x) := by
  have ht : Tendsto (fun t : X => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [h.value,ht.eventually (diff_near hv.regular),
    ht.eventually hv.value.eventually_nhds] with t hu hd he
  intro x hx
  have hl : HasDerivAt (fun r : ℝ => (t,r)) (0,1) 0 :=
    (hasDerivAt_const _ t).prodMk (hasDerivAt_id' _)
  have hc : HasDerivAt (fun r => evalVal x (V (t,r))) (evalVal x (tangent V t)) 0 :=
    (evalVal x).hasFDerivAt.comp_hasDerivAt 0 (hd.hasFDerivAt.comp_hasDerivAt _ hl)
  have hf : DifferentiableAt ℝ (lift (U t)) (turn b c 0 x) := by
    rw [turn_zero hb]; exact (lift_c2 hR _).diff hx
  have hg := hf.hasFDerivAt.comp_hasDerivAt 0 (turn_deriv hb c x)
  rw [turn_zero hb] at hg
  rw [← evalVal_eq hR hx]
  refine hc.unique (hg.congr_of_eventuallyEq ?_)
  filter_upwards [hl.continuousAt.eventually he,turn_near hb c] with r hr hT
  rw [evalVal_eq hR hx,hr hx,Function.comp_apply,Function.comp_apply,hu (hT.mem hx)]
  rfl

end CapillaryLp.DiskSpace

