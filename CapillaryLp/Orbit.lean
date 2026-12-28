import CapillaryLp.RotateLevel

/-! # Smoothness of the orthogonal orbit in the Robin space -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {k : ℕ} {a : ℝ} {g : E n → ℝ} {u v w₀ : Solution n R α}

abbrev End (n : ℕ) := E n →L[ℝ] E n
abbrev eye (n : ℕ) : End n := ContinuousLinearMap.id ℝ _

theorem ortho_eye (n : ℕ) : Ortho (eye n) := fun _ _ => rfl

def SmoothOrbit (R : ℝ) (β : ℝ≥0) (f : E n → ℝ) : Prop :=
  ∃ F : End n → Solution n R β, ContDiffAt ℝ ∞ F (eye n) ∧
    ∀ᶠ T in 𝓝 (eye n), Ortho T → EqOn (lift (F T)) (f ∘ T) (disk n R)

theorem Level.orbit (h : Level k a g u) (hR : 0 < R) (hβ : 0 < β) (hb : β < α)
    (hα : α ≤ 1) (hk : 1 ≤ k) (hkn : k < n) (ha : 0 < a) (hak : a < k)
    (hg : ContDiffOn ℝ ∞ g (disk n R)) : SmoothOrbit R β (lift u) := by
  obtain ⟨b,hb'⟩ := exists_model (R:=R) n (hb.le.trans hα)
  let z : Argument n R β := ((a,b),inclusion hb.le u)
  have hw : WeakInput k z := (h.lower hb.le).weak hR ha hak hb'
  obtain ⟨G,hG,hleft,_⟩ := inverse_exists hw.pos
    (hw.bijective hR hβ (hb.trans_le hα) hk hkn)
  obtain ⟨F,hF,hF'⟩ := data_orbit hR (hb.le.trans hα) hg (h.even hR hα)
  have he : F (eye n) = curvature k z := by
    refine Subtype.ext (HolderSpace.ext fun p => ?_)
    exact (hF' _ (ortho_eye _) p).trans ((h.lower hb.le).curv hR hb' p).symm
  refine ⟨G ∘ F,?_,?_⟩
  · rw [← he] at hG
    exact hG.comp _ hF.contDiffAt
  have hex (T : End n) : ∃ v : Solution n R α, ‖v‖ ≤ 2 * ‖u‖ ∧
      (Ortho T → EqOn (lift v) (lift u ∘ T) (disk n R)) := by
    by_cases ht : Ortho T
    · obtain ⟨v,hv,hv'⟩ := ht.solution hR (hβ.trans hb) u
      exact ⟨v,hv',fun _ => hv⟩
    exact ⟨0,by simp,fun h => (ht h).elim⟩
  choose v hv hv' using hex
  let l := 𝓝[{T : End n | Ortho T}] (eye n)
  have hlim : Tendsto (fun T => inclusion hb.le (v T)) l (𝓝 z.2) := by
    apply inclusion_tendsto_of_pointwise hR hb hv
    intro x hx
    have hc : Continuous (fun T : End n => lift u (T x)) :=
      (lift_cd hR _).continuous.comp (continuous_id.clm_apply continuous_const)
    apply (hc.continuousAt.continuousWithinAt (s:={T | Ortho T}) (x:=eye n)).tendsto.congr'
    exact eventually_mem_nhdsWithin.mono fun T hT => (hv' _ hT hx).symm
  filter_upwards [eventually_nhdsWithin_iff.mp (hlim.eventually hleft)] with T ht
  intro hT
  have hl := ht hT
  have he' : F T = curvature k (z.1,inclusion hb.le (v T)) := by
    refine Subtype.ext (HolderSpace.ext fun p => ?_)
    exact (hF' _ hT p).trans (((h.rotate hR hT (hv' T hT)).lower hb.le).curv hR hb' p).symm
  rw [Function.comp_apply,he',hl,lift_inclusion]
  exact hv' _ hT

end CapillaryLp.DiskSpace

