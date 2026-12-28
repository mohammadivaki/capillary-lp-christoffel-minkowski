import CapillaryLp.GeometricEquation

/-! # The uniform height estimates in Section 3 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

variable {a b l H Q : ℝ}

/-- A surface invariant under rotation around the vertical axis. -/
def RotationalSurface (Γ : Set (E (n+1))) : Prop :=
  ∀ q ∈ Γ, ∀ z, ‖z‖ = ‖q‖ → ⟪z,vertical n⟫ = ⟪q,vertical n⟫ → z ∈ Γ

theorem RotationalSurface.even (h : RotationalSurface Γ) : EvenSurface Γ := by
  intro q hq
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  refine h _ hq _ ?_ ?_
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [reflection_ambient,ambient_norm_sq,ambient_norm_sq]
    simp [reflection]
  · rw [reflection_ambient,vertical_component,vertical_component]
    rfl

theorem lemma_3_1_surface (hn : 0 < n) (hθ : Acute θ) (hk : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hH : 0 < H) :
    ∃ M : ℝ, 1 < M ∧ ∀ (Γ : Set (E (n+1))) (φ s : E n → ℝ) (Q : ℝ),
      PrescribedSurface θ k Q φ s Γ → Between (Real.tan θ) l H φ →
      1 ≤ Q → Q ≤ p → ∀ x ∈ disk n (Real.tan θ), s x ≤ M := by
  obtain ⟨_,M,_,hm,hb⟩ := lemma_3_1 hn hθ.tan_pos hk hp hl hH
  refine ⟨_,hm,fun Γ φ s Q h hφ hQ hQ' => ?_⟩
  simpa only [support_lift] using (hb _ _ _ (h.solves hn hθ hk) hφ hQ hQ').2

theorem lemma_3_3_surface (hn : 0 < n) (hθ : Acute θ) (hk : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hl' : l ≤ 1) (hQ : Q ≤ p) (h : PrescribedSurface θ k Q φ s Γ)
    (hφ : ∀ x ∈ disk n (Real.tan θ), l ≤ φ x) :
    ∃ x ∈ disk n (Real.tan θ),
      (l / (n.choose k:ℝ)) ^ (1 / (k+1-p:ℝ)) *
        (1 - Real.cos θ) ^ ((k:ℝ) / (k+1-p:ℝ)) ≤ s x := by
  simpa only [support_lift] using lemma_3_3 hθ hk hp hl hl' hQ (h.solves hn hθ hk) hφ

/-- Uniform height and support bounds for even surfaces. The proof uses
comparison of the gradient images of convex functions. -/
theorem theorem_3_11 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hH : 0 < H) :
    ∃ δ M : ℝ, 0 < δ ∧ 1 < M ∧ ∀ (Γ : Set (E (n+1))) (φ s : E n → ℝ) (Q : ℝ),
      PrescribedSurface θ k Q φ s Γ → EvenSurface Γ → Between (Real.tan θ) l H φ →
      1 ≤ Q → Q ≤ p → IsGreatest ((fun q => ⟪q,vertical n⟫) '' Γ) (s 0) ∧
        δ ≤ s 0 ∧ Between (Real.tan θ) (δ * Real.cos θ) M s := by
  have hn : 0 < n := by omega
  obtain ⟨δ,M,hδ,hm,hb⟩ := noncollapse hθ hk hkn hp hl hH
  refine ⟨_,_,hδ,hm,fun Γ φ s Q h he hφ hQ hQ' => ?_⟩
  obtain ⟨_,hh,hb'⟩ := hb _ _ _ (h.solves hn hθ hkn) hφ hQ hQ'
  refine ⟨h.support.height hθ.tan_pos,?_,?_⟩
  · simpa only [lift,w_zero,one_mul] using hh
  · simpa only [support_lift] using hb' (h.even he)

theorem theorem_3_4 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hH : 0 < H) :
    ∃ δ M : ℝ, 0 < δ ∧ 1 < M ∧ ∀ (Γ : Set (E (n+1))) (φ s : E n → ℝ) (Q : ℝ),
      PrescribedSurface θ k Q φ s Γ → RotationalSurface Γ → Between (Real.tan θ) l H φ →
      1 ≤ Q → Q ≤ p → IsGreatest ((fun q => ⟪q,vertical n⟫) '' Γ) (s 0) ∧
        δ ≤ s 0 ∧ Between (Real.tan θ) (δ * Real.cos θ) M s := by
  obtain ⟨δ,M,hδ,hm,hb⟩ := theorem_3_11 hθ hk hkn hp hl hH
  exact ⟨_,_,hδ,hm,fun Γ φ s Q h he => hb Γ φ s Q h he.even⟩


end CapillaryLp

