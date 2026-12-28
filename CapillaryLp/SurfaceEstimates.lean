import CapillaryLp.EveryExponent
import CapillaryLp.GeometricEquation

/-! # The estimates of Section 4 for hypersurfaces in local coordinates -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

open scoped NNReal
variable {α B C : ℝ≥0} {J : Set ℝ} {Q : ℝ → ℝ} {Φ : ℝ → E n → ℝ}
  {q : ℝ} {m i : ℕ}

theorem PrescribedSurface.smooth_solution (h : PrescribedSurface θ k q φ s Γ)
    (hn : 0 < n) (hθ : Acute θ) (hk : k ≤ n) (he : EvenSurface Γ) :
    ∃ u, Solves (Real.tan θ) k q φ u ∧ EvenOn (Real.tan θ) u ∧ Smooth (Real.tan θ) u ∧
      EqOn (CapillaryLp.support u) s (disk n (Real.tan θ)) := by
  obtain ⟨K,ν,hΓ⟩ := h.surface
  obtain ⟨u,hu,hs,hg,_⟩ := hΓ.parametrization hθ hn
  have hh : Supports (Real.tan θ) Γ (CapillaryLp.support u) := hg.symm ▸ hu.supports
  have heq := hh.unique h.support
  have hq := (h.spherical hn hθ).congr hθ (smooth_support hs).reg heq.symm
  have he' := (hu.even_iff hθ.tan_pos).mp (hg ▸ he)
  refine ⟨u,⟨hu,fun _ hx => hu.support_pos hn hθ.tan_pos he' hx,?_⟩,he',hs,heq⟩
  intro x hx
  rw [← sigma_eigen (hu.reg _ hx) hk]
  exact hq.equation x hx

theorem lemma_4_1_surface (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : p < k+1) (hφ : C2 (Real.tan θ) φ) (hpos : Positive (Real.tan θ) φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Icc 1 p, ∀ Γ s, ∀ h : PrescribedSurface θ k q φ s Γ,
      EvenSurface Γ → ∀ (x : E n) (hx : x ∈ disk n (Real.tan θ)),
      Matrix.eigenEsymm (raised (gMat x) (tauMat s x))
        (raised_symm _ (tauMat_symm (h.regular x hx))) 1 ≤ C := by
  obtain ⟨C,hC,hb⟩ := lemma_4_1 hθ.tan_pos hk hkn.le hp hφ hpos
  refine ⟨C,hC,fun q hq Γ s h he x hx => ?_⟩
  obtain ⟨u,hu,he',hs,hf⟩ := h.smooth_solution (by omega) hθ hkn.le he
  have h4 : C4 (Real.tan θ) u := fun _ hy => (hs _ hy).of_le (by simp)
  have ht := hb q hq u hu he' h4 x hx
  rw [← sigma_eigen (hu.cap.reg x hx) (by omega : 1 ≤ n)] at ht
  have hτ := tauMat_eqOn hθ.tan_pos (smooth_support hs).reg h.regular hf hx
  simpa only [hτ] using ht

theorem proposition_4_2_surface (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : p < k+1) (hφ : Smooth (Real.tan θ) φ) (hpos : Positive (Real.tan θ) φ) (m : ℕ) :
    ∃ B : ℝ≥0, 0 < B ∧ ∀ q ∈ Icc 1 p, ∀ Γ s, PrescribedSurface θ k q φ s Γ → EvenSurface Γ →
      ∀ α : ℝ≥0, α ≤ 1 → DerivativeBounds (Real.tan θ) α B m s := by
  have h : SmoothPath (Real.tan θ) p (Icc 1 p) id (fun _ => φ) :=
    ⟨constant_path hφ.reg hpos p,fun _ _ => contDiffAt_id,
      fun t _ x hx => (hφ _ hx).comp (t,x) contDiffAt_snd⟩
  obtain ⟨B,hB,hb⟩ := h.every hθ.tan_pos hk hkn hp m
  refine ⟨B,hB,fun q hq Γ s hs he α ha => ?_⟩
  obtain ⟨u,hu,he',hd,hf⟩ := hs.smooth_solution (by omega) hθ hkn.le he
  exact (hb q hq u hu he' hd α ha).congr hf

end CapillaryLp

