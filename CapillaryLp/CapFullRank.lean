import CapillaryLp.PrescribedRegularity
import CapillaryLp.FullRank

/-! # The constant rank theorem in the coordinates of the translated cap -/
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


theorem extend_four (hθ : Acute θ) (hσ : ContDiffOn ℝ 4 σ (unitCap n θ)) :
    ∃ s, C4 (Real.tan θ) s ∧ EqOn s (pull θ σ) (disk n (Real.tan θ)) := by
  have hh : ContDiffOn ℝ 4 (pull θ σ) (disk n (Real.tan θ)) :=
    hσ.comp ((zeta_smooth n _).of_le (by simp)).contDiffOn (zeta_bijective n hθ).mapsTo
  obtain ⟨s,hs,he⟩ := extend_disk (m:=4) hθ.tan_pos hh
  exact ⟨s,fun _ _ => hs.contDiffAt,he⟩

theorem structural_conditions (hθ : Acute θ)
    (hΦ : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hc : ∀ q ∈ unitCap n θ, ∀ a, 0 ≤ capTau θ (capPower k Q Φ) q a a)
    (hb : ∀ q ∈ unitCap n θ ∩ ground n,
      capConormal θ (capPower k Q Φ) q ≤ Real.cot θ * capPower k Q Φ q) :
    ∃ φ, EqOn φ (pull θ Φ) (disk n (Real.tan θ)) ∧ C2 (Real.tan θ) φ ∧
      Positive (Real.tan θ) φ ∧
      (∀ x ∈ disk n (Real.tan θ), ∀ a, 0 ≤ tau (transform k Q φ) x a a) ∧
      (∀ x, ‖x‖ = Real.tan θ → fderiv ℝ (transform k Q φ) x (mu (Real.tan θ) x) ≤
        Real.cot θ * transform k Q φ x) := by
  obtain ⟨φ,hφ,he⟩ := extend_two hθ hΦ
  have hm := (zeta_bijective n hθ).mapsTo
  have hp' : Positive (Real.tan θ) φ := fun _ hx => (he hx).symm ▸ hp _ (hm hx)
  have ht : C2 (Real.tan θ) (transform k Q φ) := fun x hx =>
    cd_transform (hφ _ hx) (hp' x hx) _ _
  have hh : EqOn (transform k Q φ) (pull θ (capPower k Q Φ)) (disk n (Real.tan θ)) := by
    intro x hx
    rw [transform,he hx]
    rfl
  refine ⟨φ,he,hφ,hp',fun x hx a => ?_,fun x hx => ?_⟩
  · rw [← capTau_zeta hθ hx ht hh]
    exact hc _ (hm hx) _
  · have hu := mem_disk.mpr hx.le
    rw [← capConormal_zeta hθ hu (ht.diff hu) hh,hh hu]
    exact hb _ ⟨hm hu,(zeta_ground hθ).mpr hx⟩

/-- Theorem 5.1. The conclusion applies to each eigenvalue, including the smallest one. -/
theorem theorem_5_1 (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n) (hQ : 1 ≤ Q)
    (hΦ : ContDiffOn ℝ 2 Φ (unitCap n θ)) (hp : ∀ q ∈ unitCap n θ, 0 < Φ q)
    (hc : ∀ q ∈ unitCap n θ, ∀ a, 0 ≤ capTau θ (capPower k Q Φ) q a a)
    (hb : ∀ q ∈ unitCap n θ ∩ ground n,
      capConormal θ (capPower k Q Φ) q ≤ Real.cot θ * capPower k Q Φ q)
    (hσ : ContDiffOn ℝ 4 σ (unitCap n θ)) (hpos : ∀ q ∈ unitCap n θ, 0 < σ q)
    (ht : ∀ q ∈ unitCap n θ, ∀ a, 0 ≤ capTau θ σ q a a)
    (he : CapEquation θ k Q Φ σ) :
    ∀ q ∈ unitCap n θ, ∃ h : (capTensor θ σ q).IsHermitian,
      ∀ i : Fin n, 0 < (raised_symm (capMetric θ q) h).eigenvalues i := by
  obtain ⟨φ,hφ,hr,hφ',hf,hb'⟩ := structural_conditions hθ hΦ hp hc hb
  obtain ⟨s,hs,hs'⟩ := extend_four hθ hσ
  have hh := (cap_equation_iff hθ hs.c3.c2 hs' hφ).mp he
  have hm := zeta_bijective n hθ
  have hp' : Positive (Real.tan θ) s := fun _ hx => (hs' hx).symm ▸ hpos _ (hm.mapsTo hx)
  have ht' (x) (hx : x ∈ disk n (Real.tan θ)) (a : E n) : 0 ≤ tau s x a a := by
    rw [← capTau_zeta hθ hx hs.c3.c2 hs']
    exact ht _ (hm.mapsTo hx) a
  intro q hq
  obtain ⟨x,hx,rfl⟩ := hm.surjOn hq
  rw [capTensor_zeta hθ hx hs.c3.c2 hs',capMetric,coordinates_zeta]
  exact ⟨tauMat_symm (hs.c3.c2 _ hx),CapillaryLp.theorem_5_1 hθ hk hkn hQ hr hφ' hf hb'
    hs hp' ht' hh.robin hh.equation x hx⟩


end Wide

end CapillaryLp

