import CapillaryLp.WideClassical
import CapillaryLp.MixedCharacterization

/-! # Equality in the Alexandrov–Fenchel inequality on the translated cap -/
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

theorem proportional_chart (hθ : Acute θ) (hu : AffineSupport θ Φ u) (hv : AffineSupport θ Ψ v)
    (c : ℝ) (L : E n →L[ℝ] ℝ) :
    EqOn v (c • u + ⇑L) (disk n (Real.tan θ)) ↔
      ∀ q ∈ unitCap n θ, Ψ q = c * Φ q + L ((ambient n).symm q).1 := by
  have he (x : E n) (hx : x ∈ disk n (Real.tan θ)) :
      (v x = (c • u + ⇑L) x) ↔
      (Ψ (zeta (Real.tan θ) x) = c * Φ (zeta (Real.tan θ) x) +
        L ((ambient n).symm (zeta (Real.tan θ) x)).1) := by
    have hu' : u x / w x = Φ (zeta (Real.tan θ) x) := hu.value hx
    have hv' : v x / w x = Ψ (zeta (Real.tan θ) x) := hv.value hx
    rw [← hu',← hv',zeta_chart]
    simp only [ContinuousLinearEquiv.symm_apply_apply,chart,normal,pole,Prod.fst_sub,sub_zero,
      map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,← mul_div_assoc,
      ← add_div,div_left_inj₀ (w_pos x).ne']
  constructor
  · intro h q hq
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    exact (he _ hx).mp (h hx)
  exact fun h x hx => (he _ hx).mpr (h _ ((zeta_bijective n hθ).mapsTo hx))

theorem alexandrov_fenchel_eq_iff (hθ : Acute θ) {s t : E (n+3) → ℝ}
    {V : Fin (n+1) → E (n+3) → ℝ} (hs : IsCapSupport θ s) (ht : IsCapSupport θ t)
    (hV : ∀ i, IsCapSupport θ (V i)) :
    capillaryVolume θ s (Fin.cons s V) * capillaryVolume θ t (Fin.cons t V) =
      capillaryVolume θ s (Fin.cons t V) ^ 2 ↔
    ∃ (c : ℝ) (L : E (n+2) →L[ℝ] ℝ), 0 < c ∧
      ∀ q ∈ unitCap (n+2) θ, t q = c * s q + L ((ambient (n+2)).symm q).1 := by
  have hn : 0 < n+2 := by omega
  have he {f : E (n+3) → ℝ} (h : IsCapSupport θ f) :
      ∃ U : Caps (n+2) (Real.tan θ), BodySupport θ f (solid (Real.tan θ) U.val) ∧
        AffineSupport θ f U.val := by
    obtain ⟨Γ,K,ν,hΓ,hf⟩ := h
    have hh : BodySupport θ f K := ⟨Γ,ν,hΓ,hf⟩
    obtain ⟨U,hu,hk⟩ := hh.affine hθ hn
    exact ⟨U,hk.symm ▸ hh,hu⟩
  obtain ⟨A,hA,hA'⟩ := he hs
  obtain ⟨B,hB,hB'⟩ := he ht
  choose X hX _ using fun i => he (hV i)
  rw [capillaryVolume_eq hθ hn hA (hA.cons hX),capillaryVolume_eq hθ hn hB (hB.cons hX),
    capillaryVolume_eq hθ hn hA (hB.cons hX),af_homothety_iff hθ.tan_pos A B X]
  exact exists_congr fun c => exists_congr fun L => and_congr_right
    (fun _ => proportional_chart hθ hA' hB' c L)

end Wide

end CapillaryLp

