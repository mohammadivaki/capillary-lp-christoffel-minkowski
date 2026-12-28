import CapillaryLp.IndexReduction

/-! # The initial normalization and the degree of the boundary problem -/
noncomputable section

open Set Metric Filter Topology Dynamics

namespace CapillaryLp.Index

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} {I : Set ℝ} {F : ℝ × X → Y} {A : ℝ × X → X}
    {p q : ℝ} {x x₀ : X}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Reference

variable (T : Reference X Y Z) {J : Y →L[ℝ] V} {L : X → Y →L[ℝ] V}

structure Frozen (U : Set X) (p : ℝ) (x₀ : X) (F : ℝ × X → Y) (J : Y →L[ℝ] V)
    (L : X → Y →L[ℝ] V) : Prop where
  openSet : IsOpen U
  initial : x₀ ∈ U
  zero : T.equation F (1,x₀) = 0
  deriv : HasFDerivAt (fun x => F (1,x)) T.D x₀
  reference : L x₀ = J
  operator : ContinuousAt L x₀
  invertible : ∀ x ∈ T.sectionSet U, (L x).IsInvertible
  cont : ContinuousOn (T.step F J L) (Icc 1 p ×ˢ T.sectionSet U)
  compact : IsCompact (closure (T.step F J L '' (Icc 1 p ×ˢ T.sectionSet U)))

variable {T} [CompleteSpace X] [CompleteSpace Y]

theorem Frozen.reduce (h : T.Frozen U p x₀ F J L) (hp : 1 ≤ p)
    (hi : ∀ q ∈ Icc 1 p, ∀ x ∈ closure U, T.equation F (q,x) = 0 → x ∈ U) :
    ∃ G, Reduction (Icc 1 p) U (T.equation F) G ∧
      EqOn G (T.step F J L) (Icc 1 p ×ˢ T.sectionSet U) ∧
      (∀ z, T.B (G z) = 0) ∧ HasFDerivAt (fun x => G (1,x)) (0 : X →L[ℝ] X) x₀ := by
  obtain ⟨hz,hb⟩ := T.equation_zero.mp h.zero
  have hj : J.IsInvertible := h.reference ▸ h.invertible x₀ ⟨subset_closure h.initial,hb⟩
  have hd := T.step_derivative hj h.reference h.operator hz h.deriv
  obtain ⟨G,hG,hk,he,hb',hd'⟩ := T.extend_step hp h.openSet h.initial hb h.cont h.compact
    (fun _ _ => T.right _) hd
  refine ⟨G,⟨h.openSet,hG,hk,?_,hi⟩,he,hb',hd'⟩
  intro q hq x hx
  by_cases hm : T.B x = 0
  · have hs : x ∈ T.sectionSet U := ⟨hx,hm⟩
    rw [he (show (q,x) ∈ _ from ⟨hq,hs⟩),T.step_fixed hj (h.invertible x hs),T.equation_zero]
  exact iff_of_false (fun h' => hm (h' ▸ hb' (q,x))) (fun h' => hm (T.equation_zero.mp h').2)

theorem Frozen.degree (h : T.Frozen U p x₀ F J L) (hp : 1 ≤ p)
    (hi : ∀ q ∈ Icc 1 p, ∀ x ∈ closure U, T.equation F (q,x) = 0 → x ∈ U)
    (hu : ∀ x ∈ U, T.equation F (1,x) = 0 → x = x₀) :
    ∃ G, Reduction (Icc 1 p) U (T.equation F) G ∧
      EqOn G (T.step F J L) (Icc 1 p ×ˢ T.sectionSet U) ∧
      HasFDerivAt (fun x => G (1,x)) (0 : X →L[ℝ] X) x₀ ∧
      ∀ q ∈ Icc 1 p, index U G q = 1 ∧ ∃ x ∈ U, T.equation F (q,x) = 0 := by
  obtain ⟨G,hG,he,_,hd⟩ := h.reduce hp hi
  exact ⟨G,hG,he,hd,fun _ hq => hG.index_one hq h.initial h.zero hu hd⟩

end Reference

end CapillaryLp.Index
