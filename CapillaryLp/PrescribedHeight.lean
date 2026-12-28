import CapillaryLp.PrescribedCap

/-! # The estimates on the support and height in Section 3 -/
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

variable {l H Q : ℝ}


theorem lemma_3_1 (hn : 0 < n) (hθ : Acute θ) (hk : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hH : 0 < H) :
    ∃ M : ℝ, 1 < M ∧ ∀ (Γ : Set (E (n+1))) K ν Φ Q,
      PrescribedCap θ k Q Φ Γ K ν → BoundedOnCap θ l H Φ → Q ∈ Icc 1 p →
      ∀ q ∈ unitCap n θ, capSupport θ Γ ν q ≤ M := by
  obtain ⟨M,hm,hb⟩ := lemma_3_1_surface hn hθ hk hp hl hH
  refine ⟨M,hm,fun Γ K ν Φ Q h hΦ hQ q hq => ?_⟩
  obtain ⟨_,_,_,_,_,ha,hs⟩ := h.chart hn hθ hk
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  exact (ha.value hx).symm.le.trans (hb _ _ _ _ hs (hΦ.pull hθ) hQ.1 hQ.2 x hx)

theorem lemma_3_3 (hn : 0 < n) (hθ : Acute θ) (hk : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hl' : l ≤ 1) (hQ : Q ≤ p) (h : PrescribedCap θ k Q Φ Γ K ν)
    (hΦ : ∀ q ∈ unitCap n θ, l ≤ Φ q) :
    ∃ M : ℝ, IsGreatest (capSupport θ Γ ν '' unitCap n θ) M ∧
      (l / (n.choose k:ℝ)) ^ (1 / (k+1-p:ℝ)) *
        (1 - Real.cos θ) ^ ((k:ℝ) / (k+1-p:ℝ)) ≤ M := by
  obtain ⟨_,_,_,_,_,ha,hs⟩ := h.chart hn hθ hk
  have hm := (zeta_bijective n hθ).mapsTo
  obtain ⟨x,hx,he⟩ := lemma_3_3_surface hn hθ hk hp hl hl' hQ hs (fun _ hx => hΦ _ (hm hx))
  obtain ⟨q,hq,hmax⟩ := (unitCap_compact n (of_acute hθ)).exists_isMaxOn
    ⟨_,hm hx⟩ (support_smooth h.surface (of_acute hθ)).continuousOn
  refine ⟨_,⟨mem_image_of_mem _ hq,?_⟩,he.trans ((ha.value hx).le.trans (hmax (hm hx)))⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hmax hy

def HeightBounds (θ δ M : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) :=
  ∃ h, IsGreatest ((fun q => ⟪q,vertical n⟫) '' Γ) h ∧ δ ≤ h ∧
    BoundedOnCap θ (δ * Real.cos θ) M (capSupport θ Γ ν)

theorem theorem_3_11 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hH : 0 < H) :
    ∃ δ M : ℝ, 0 < δ ∧ 1 < M ∧ ∀ (Γ : Set (E (n+1))) K ν Φ Q,
      PrescribedCap θ k Q Φ Γ K ν → EvenSurface Γ → BoundedOnCap θ l H Φ →
      Q ∈ Icc 1 p → HeightBounds θ δ M Γ ν := by
  obtain ⟨δ,M,hδ,hM,hb⟩ := CapillaryLp.theorem_3_11 hθ hk hkn hp hl hH
  refine ⟨δ,M,hδ,hM,fun Γ K ν Φ Q h he hΦ hQ => ?_⟩
  obtain ⟨_,_,_,_,_,ha,hs⟩ := h.chart (by omega) hθ hkn
  obtain ⟨hh,hlo,hbd⟩ := hb _ _ _ _ hs he (hΦ.pull hθ) hQ.1 hQ.2
  refine ⟨_,hh,hlo,fun q hq => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  have hu := hbd x hx
  rw [ha.value hx] at hu
  exact hu

theorem theorem_3_4 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hH : 0 < H) :
    ∃ δ M : ℝ, 0 < δ ∧ 1 < M ∧ ∀ (Γ : Set (E (n+1))) K ν Φ Q,
      PrescribedCap θ k Q Φ Γ K ν → RotationalSurface Γ → BoundedOnCap θ l H Φ →
      Q ∈ Icc 1 p → HeightBounds θ δ M Γ ν := by
  obtain ⟨δ,M,hδ,hM,hb⟩ := theorem_3_11 hθ hk hkn hp hl hH
  exact ⟨δ,M,hδ,hM,fun Γ K ν Φ Q h he => hb Γ K ν Φ Q h he.even⟩


end Wide

end CapillaryLp

