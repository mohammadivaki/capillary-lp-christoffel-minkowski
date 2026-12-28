import CapillaryLp.VelocityGain

/-! # Continuity of rotations in a smaller Hölder space -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
    {U : X → Solution n R α} {O : X → End n} {k : ℕ} {a c : ℝ} {g : E n → ℝ}
    {u v w₀ : Solution n R α} {b : H n R α (E n)} {t : X} {T : End n}

theorem Motion.start (h : Motion O) (u : Solution n R α) (hR : 0 < R)
    (hβ : 0 < β) (hb : β < α) :
    ∃ V : X → Solution n R β, ContDiffAt ℝ 0 V 0 ∧ V 0 = inclusion hb.le u ∧
      ∀ᶠ t in 𝓝 0, EqOn (lift (V t)) (lift u ∘ O t) (disk n R) := by
  have hex (t : X) : ∃ v : Solution n R α, ‖v‖ ≤ 2 * ‖u‖ ∧
      (Ortho (O t) → EqOn (lift v) (lift u ∘ O t) (disk n R)) := by
    by_cases ht : Ortho (O t)
    · obtain ⟨v,hv,hv'⟩ := ht.solution hR (hβ.trans hb) u
      exact ⟨v,hv',fun _ => hv⟩
    exact ⟨0,by simp,fun h => (ht h).elim⟩
  choose v hv he using hex
  have hh : v 0 = u := by
    apply solution_ext hR
    have hu := he 0 h.orthogonal.self_of_nhds
    rw [h.base] at hu
    exact hu
  refine ⟨fun t => inclusion hb.le (v t),contDiffAt_zero.mpr ?_,by simp only [hh],?_⟩
  · have hc : ∀ᶠ t in 𝓝 0, ContinuousAt (fun r => inclusion hb.le (v r)) t := by
      filter_upwards [diff_near h.smooth,eventually_eventually_nhds.mpr h.orthogonal] with t ht ht'
      apply inclusion_tendsto_of_pointwise hR hb hv
      intro x hx
      rw [he _ ht'.self_of_nhds hx]
      have hd := ((lift_cd hR u).continuous.continuousAt.comp
        (ht.continuousAt.clm_apply (continuousAt_const (y:=x))))
      exact hd.tendsto.congr' (ht'.mono fun _ hr => (he _ hr hx).symm)
    exact ⟨_,hc,fun _ ht => ht.continuousWithinAt⟩
  · filter_upwards [h.orthogonal] with t ht
    rw [lift_inclusion]
    exact he _ ht

def SmoothRotations (R : ℝ) (α : ℝ≥0) (f : E n → ℝ) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {P : V → End n}, Motion P →
    ∃ W : V → Solution n R α, OrbitFamily f P W

theorem SmoothOrbit.rotations {f : E n → ℝ} (h : SmoothOrbit R α f) : SmoothRotations R α f :=
  fun hP => h.family hP

end CapillaryLp.DiskSpace

