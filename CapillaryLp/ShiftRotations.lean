import CapillaryLp.MotionBase
import CapillaryLp.ShiftPower

/-! # Smoothness of the rotations at the exponent one

In the auxiliary equation the exponent of the unknown is c. Its right hand
side depends on the value of the rotated solution. The extra derivative of
this value in the Hölder norm permits induction on the order of regularity.
-/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {U : X → Solution n R α} {O : X → End n} {k : ℕ} {a c : ℝ} {g : E n → ℝ}
    {u v w₀ : Solution n R α} {b : H n R α (E n)} {t : X} {T : End n}

theorem Level.motion (h : Level k a g u) (hR : 0 < R) (hα : 0 < α) (ha : α < 1)
    (hk : 1 ≤ k) (hkn : k < n) (hg : ContDiffOn ℝ ∞ g (disk n R))
    (hO : Motion O) (he : ∀ᶠ t in 𝓝 0, EqOn (lift (U t)) (lift u ∘ O t) (disk n R))
    (h0 : U 0 = u) (hc : ContDiffAt ℝ 0 U 0) : ContDiffAt ℝ ∞ U 0 := by
  obtain ⟨b,hb⟩ := exists_model (R:=R) n ha.le
  let c : ℝ := 1/2
  have hck : c < k := by unfold c; linarith [(show (1:ℝ) ≤ k by exact_mod_cast hk)]
  have hw := h.weak_shift hR (by norm_num : 0 < c) hck hb
  obtain ⟨G,hG,hleft,_⟩ := inverse_exists hw.pos (hw.bijective hR hα ha hk hkn)
  obtain ⟨F,hF,hF'⟩ := data_orbit hR ha.le hg (h.even hR ha.le)
  let Y (t : X) := (F (O t),value (U t))
  have hs : ContDiffAt ℝ ∞ (shiftData (a-c)) (Y 0) := by
    apply shiftData_smooth
    intro p
    simp only [Y,h0,value_apply,jet_at hR]
    exact h.pos _ p.2
  have hh : ∀ᶠ t in 𝓝 0, curvature k ((c,b),U t) = shiftData (a-c) (Y t) := by
    filter_upwards [hO.orthogonal,he] with t ht he'
    exact (h.rotate hR ht he').curv_shift hR hb (hF' _ ht) _
  have hG' : ContDiffAt ℝ ∞ G (shiftData (a-c) (Y 0)) := by
    rw [← hh.self_of_nhds,h0]
    exact hG
  have hl : Tendsto U (𝓝 0) (𝓝 u) := by rw [← h0]; exact hc.continuousAt.tendsto
  have hfix : U =ᶠ[𝓝 0] (G ∘ shiftData (a-c)) ∘ Y := by
    filter_upwards [hl.eventually hleft,hh] with t ht ht'
    exact (congrArg G ht').symm.trans ht |>.symm
  have hi := hG'.comp (Y 0) hs
  rw [contDiffAt_infty]
  intro j
  induction j with
  | zero => simpa using hc
  | succ j ih =>
    rw [Nat.cast_succ]
    have hV := motion_gain hR ha.le (lift_c2 hR u) hO he ih
    have hD := (hF.contDiffAt.comp 0 hO.smooth).of_le (by simp : (j:WithTop ℕ∞)+1 ≤ ∞)
    have hY : ContDiffAt ℝ (j+1:WithTop ℕ∞) Y 0 := hD.prodMk hV
    exact ((hi.of_le (by simp : (j:WithTop ℕ∞)+1 ≤ ∞)).comp 0 hY).congr_of_eventuallyEq hfix

theorem Level.rotations (h : Level k a g u) (hR : 0 < R) (hβ : 0 < β) (hb : β < α)
    (hα : α ≤ 1) (hk : 1 ≤ k) (hkn : k < n) (hg : ContDiffOn ℝ ∞ g (disk n R)) :
    SmoothRotations R β (lift u) := by
  intro X _ _ O ho
  obtain ⟨V,hV,h0,he⟩ := ho.start u hR hβ hb
  refine ⟨V,ho,?_,he⟩
  apply (h.lower hb.le).motion hR hβ (hb.trans_le hα) hk hkn hg ho _ h0 hV
  simpa only [lift_inclusion] using he

end CapillaryLp.DiskSpace

