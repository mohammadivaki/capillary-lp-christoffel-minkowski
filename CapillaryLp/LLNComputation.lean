import CapillaryLp.LLNDegree

/-! # The degree and the initial linearization for the same choice of shift -/
noncomputable section

open Set Metric Filter Topology Dynamics

namespace CapillaryLp.LLN

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} {E : ℝ × X → Y} {J : Y →L[ℝ] Z} {P : X → X →L[ℝ] Z}
    {p q : ℝ} {x x₀ : X} {D : X →L[ℝ] Y}

structure Computation (E : ℝ × X → Y) (J : Y →L[ℝ] Z) (P : X → X →L[ℝ] Z)
    (U : Set X) (p : ℝ) (x₀ : X) (D : X →L[ℝ] Y) : Prop where
  homotopy : Homotopy E J P U p
  continuous : ContinuousOn (K E J P) (Icc 1 p ×ˢ closure U)
  formula : ∀ q ∈ Icc 1 p, ∀ x ∈ closure U, Φ E J P q x = (P x).inverse (J (E (q,x)))
  boundary : ∀ q ∈ Icc 1 p, ∀ x ∈ frontier U, Φ E J P q x ≠ 0
  initial : x₀ ∈ U ∧ E (1,x₀) = 0
  unique : ∀ x ∈ closure U, E (1,x) = 0 → x = x₀
  linearization : HasFDerivAt (fun x => E (1,x)) D x₀ ∧ D.IsInvertible
  derivative : HasFDerivAt (Φ E J P 1) (normalized J P x₀ ∘L D) x₀
  regular : (normalized J P x₀ ∘L D).IsInvertible
  sign : degree E J P U 1 = 1 ∨ degree E J P U 1 = -1
  invariant : ∀ q ∈ Icc 1 p, degree E J P U q = degree E J P U 1
  nonzero : degree E J P U p ≠ 0
  solution : ∀ q ∈ Icc 1 p, ∃ x ∈ U, E (q,x) = 0

theorem compute [CompleteSpace X] (h : Homotopy E J P U p) (hp : 1 ≤ p)
    (hx : x₀ ∈ U) (hz : E (1,x₀) = 0) (hu : ∀ x ∈ U, E (1,x) = 0 → x = x₀)
    (hd : HasFDerivAt (fun x => E (1,x)) D x₀) (hi : D.IsInvertible) :
    Computation E J P U p x₀ D := by
  have hs := h.initial_index hp hx hz hu hd hi
  have hn : degree E J P U 1 ≠ 0 := by omega
  exact ⟨h,K_continuousOn h.equation h.cont h.iso,
    fun _ _ _ hy => phi_eq (h.iso _ hy),fun _ hq _ hy => h.no_boundary_zero hq hy,
    ⟨hx,hz⟩,fun x hy he => hu x (h.interior _ (left_mem_Icc.mpr hp) x hy he) he,⟨hd,hi⟩,
    derivative_formula h.isOpen hx h.cont h.iso hz hd,normalized_iso (h.iso _ (subset_closure hx)) h.aux hi,
    hs,fun _ hq => h.invariant hq,(h.invariant (right_mem_Icc.mpr hp)).trans_ne hn,
    fun _ hq => h.exists_zero hq hn⟩

end CapillaryLp.LLN
