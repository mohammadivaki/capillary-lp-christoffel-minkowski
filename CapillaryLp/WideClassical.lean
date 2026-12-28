import CapillaryLp.ChartVolume
import CapillaryLp.MixedIdentity

/-! # The capillary mixed volume and the Alexandrov–Fenchel inequality -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

variable {Y : E n → E (n+1)}

open scoped Pointwise

variable {r t : ℝ} {W : Set (E (n+1))}

namespace Wide

variable {a b z w₀ : E (n+1)} {c : ℝ} {D : Set (E (n+1))}

open Steiner

variable {Z : E n → E (n+1)}

variable {j : ℕ} {u₀ : Space n}

variable {Φ Ψ σ : E (n+1) → ℝ}

variable {a₁ b₁ c₁ : E n} {U : Fin n → E (n+1) → ℝ}

open Matrix ConvexBody

variable {A B : Fin n → Mat n} {C : Fin n → Solid (n+1)}


theorem mixedVolume_changeChart (hθ : Acute θ) (hu : AffineSupport θ σ u)
    {V : Fin n → Caps n (Real.tan θ)} (hV : ∀ i, AffineSupport θ (U i) (V i).val) :
    capillaryVolume θ σ U =
      capillaryMixedVolume (Real.tan θ) (support u) (fun i => support (V i).val) := by
  rw [capillaryVolume,capillaryMixedVolume,unitCap_acute n hθ]
  refine congrArg (_ * ·) (setIntegral_congr_fun
    ((zeta_meas n _).measurableSet_image' measurableSet_closedBall) ?_)
  rintro _ ⟨x,hx,rfl⟩
  simp only [coordinates_zeta,hu.value hx,mixedTerm_zeta hθ hx hV]
  rfl

theorem capillaryVolume_eq (hθ : Acute θ) (hn : 0 < n)
    (hσ : BodySupport θ σ K) (hU : ∀ i, BodySupport θ (U i) (C i)) :
    capillaryVolume θ σ U = mixedVolume (Fin.cons K C) := by
  obtain ⟨u,hu,hu'⟩ := hσ.affine hθ hn
  choose V hV hC using fun i => (hU i).affine hθ hn
  rw [mixedVolume_changeChart hθ hu hV,mixedVolume_cap hn hθ.tan_pos u.property,
    hu',show (fun i => solid (Real.tan θ) (V i).val) = C from funext hC]

theorem BodySupport.cons {A : Solid (n+2)} {V : Fin n → E (n+2) → ℝ}
    {L : Fin n → Solid (n+2)} {s : E (n+2) → ℝ} (ha : BodySupport θ s A)
    (hl : ∀ i, BodySupport θ (V i) (L i)) :
    ∀ i : Fin (n+1), BodySupport θ ((Fin.cons s V : Fin (n+1) → E (n+2) → ℝ) i)
      ((Fin.cons A L : Fin (n+1) → Solid (n+2)) i) := by
  intro i
  cases i using Fin.cases with
  | zero => simpa using ha
  | succ i => simpa using hl i

theorem alexandrov_fenchel (hθ : Acute θ) {s t : E (n+2) → ℝ}
    {V : Fin n → E (n+2) → ℝ} (hs : IsCapSupport θ s) (ht : IsCapSupport θ t)
    (hV : ∀ i, IsCapSupport θ (V i)) :
    capillaryVolume θ s (Fin.cons s V) * capillaryVolume θ t (Fin.cons t V) ≤
      capillaryVolume θ s (Fin.cons t V) ^ 2 := by
  have he {f : E (n+2) → ℝ} (h : IsCapSupport θ f) : ∃ K, BodySupport θ f K := by
    obtain ⟨Γ,K,ν,hΓ,hf⟩ := h
    exact ⟨K,Γ,ν,hΓ,hf⟩
  obtain ⟨A,hA⟩ := he hs
  obtain ⟨B,hB⟩ := he ht
  choose L hL using fun i => he (hV i)
  rw [capillaryVolume_eq hθ (Nat.succ_pos n) hA (hA.cons hL),
    capillaryVolume_eq hθ (Nat.succ_pos n) hB (hB.cons hL),
    capillaryVolume_eq hθ (Nat.succ_pos n) hA (hB.cons hL)]
  exact mv_cons_af A B L


end Wide

end CapillaryLp

