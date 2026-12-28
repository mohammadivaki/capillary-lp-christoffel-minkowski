import CapillaryLp.IndexHomotopy

/-! # The initial index with the linearization at the initial solution as reference -/
noncomputable section

open Set Metric Filter Topology Dynamics

namespace CapillaryLp.Index

variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {U : Set X} {I : Set ℝ} {F : ℝ × X → Y} {A : ℝ × X → X}
    {p q : ℝ} {x x₀ : X}

namespace Reduction

variable (h : Reduction (Icc 1 p) U F A)
include h

theorem initial_index (hp : 1 ≤ p) (hx : x₀ ∈ U) (hz : F (1,x₀) = 0)
    (hu : ∀ x ∈ U, F (1,x) = 0 → x = x₀)
    (hd : HasFDerivAt (fun x => A (1,x)) (0 : X →L[ℝ] X) x₀) : index U A 1 = 1 := by
  have hm := left_mem_Icc.mpr hp
  have ha := h.slice hm
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp h.isOpen x₀ hx
  obtain ⟨s,hs,_,h₁⟩ := leraySchauderIndex_eq_linear_of_hasFDerivAt hr (ha.2.1.mono hb)
    (ha.2.2.1.of_isClosed_subset isClosed_closure (closure_mono (image_mono hb)))
    ((h.fixed _ hm x₀ (subset_closure hx)).mpr hz) hd
    (by simp)
    (by simp [Function.Injective])
  have ht := half_pos hs
  obtain ⟨hsub,_,_,he⟩ := h₁ (s/2) ⟨ht,half_lt_self hs⟩
  have hf : {x ∈ U | A (1,x) = x} ⊆ ball x₀ (s/2) := by
    rintro x ⟨hx',hx''⟩
    rw [hu x hx' ((h.fixed _ hm x (subset_closure hx')).mp hx'')]
    exact mem_ball_self ht
  unfold index
  rw [leraySchauderIndex_excision ha isOpen_ball (hsub.trans hb) hf,he]
  exact leraySchauderIndex_const_of_mem isOpen_ball (mem_ball_self ht)

theorem index_one (hq : q ∈ Icc 1 p) (hx : x₀ ∈ U) (hz : F (1,x₀) = 0)
    (hu : ∀ x ∈ U, F (1,x) = 0 → x = x₀)
    (hd : HasFDerivAt (fun x => A (1,x)) (0 : X →L[ℝ] X) x₀) :
    index U A q = 1 ∧ ∃ x ∈ U, F (q,x) = 0 := by
  have h₁ := h.initial_index (hq.1.trans hq.2) hx hz hu hd
  exact ⟨(h.invariant hq).trans h₁,h.exists_zero hq (h₁.trans_ne one_ne_zero)⟩

end Reduction

end CapillaryLp.Index
