import CapillaryLp.MixedJets

/-! # Smooth families of orthogonal transformations -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ} {R : ℝ} {α β : ℝ≥0} {x y : E n}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ} {s : Set (E n)}
  {U : X → Solution n R α} {O : X → End n} {u : E n → ℝ}

structure Motion (O : X → End n) : Prop where
  smooth : ContDiffAt ℝ ∞ O 0
  base : O 0 = eye n
  orthogonal : ∀ᶠ t in 𝓝 0, Ortho (O t)

structure OrbitFamily (u : E n → ℝ) (O : X → End n) (U : X → Solution n R α) : Prop
    extends Motion O where
  regular : ContDiffAt ℝ ∞ U 0
  value : ∀ᶠ t in 𝓝 0, EqOn (lift (U t)) (u ∘ (O t)) (disk n R)

theorem SmoothOrbit.family (h : SmoothOrbit R α u) (ho : Motion O) :
    ∃ U : X → Solution n R α, OrbitFamily u O U := by
  obtain ⟨F,hF,he⟩ := h
  have hh : ContDiffAt ℝ ∞ F (O 0) := by rw [ho.base]; exact hF
  have ht := ho.smooth.continuousAt.tendsto
  rw [ho.base] at ht
  refine ⟨F ∘ O,ho,hh.comp 0 ho.smooth,?_⟩
  filter_upwards [ho.orthogonal,ht.eventually he] with t h₁ h₂
  exact h₂ h₁

theorem OrbitFamily.center (h : OrbitFamily u O U) : EqOn (lift (U 0)) u (disk n R) := by
  have he := h.value.self_of_nhds
  rw [h.base] at he
  exact he

theorem OrbitFamily.deriv {a : X} {v : Solution n R α} (hR : 0 < R)
    (hx : x ∈ disk n R) (hd : HasDerivAt (fun t : ℝ => U (t • a)) v 0) :
    HasDerivAt (fun t : ℝ => lift (U (t • a)) x) (lift v x) 0 := by
  rw [← evalVal_eq hR hx]
  exact ((evalVal x).hasFDerivAt.comp_hasDerivAt 0 hd).congr_of_eventuallyEq
    (Eventually.of_forall fun _ => (evalVal_eq hR hx _).symm)

def Gradients (s : Set (E n)) (m : ℕ) (R : ℝ) (α : ℝ≥0) (u : E n → ℝ) : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → End n} {F : V → Solution n R α}, OrbitFamily u T F →
      AllMixed s m (fun t x => fderiv ℝ (lift (F t)) x)

theorem gradients_one (hR : 0 < R) (hs : s ⊆ disk n R) (α : ℝ≥0) (u : E n → ℝ) :
    Gradients s 1 R α u := fun h => mixed_first hR hs h.regular

end CapillaryLp.DiskSpace

