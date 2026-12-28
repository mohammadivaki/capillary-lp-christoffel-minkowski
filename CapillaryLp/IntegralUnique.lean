import CapillaryLp.KeyInequalities
import CapillaryLp.StereoReconstruction

/-! # Equality in the two inequalities of Section 6 -/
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

variable {τ : E (n+1) → ℝ} {Λ : Set (E (n+1))} {P : Solid (n+1)} {N : E (n+1) → E (n+1)}
variable {α β M : ℝ}

variable {A B C X Y d : ℝ}

theorem power_order (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 1 < p) (hpk : p < k+1)
    (h : PrescribedCap θ k p Φ Γ K ν) (h' : PrescribedCap θ k p Φ Λ P N) :
    powerIntegral θ p Φ (capSupport θ Γ ν) ≤ powerIntegral θ p Φ (capSupport θ Λ N) := by
  obtain ⟨hx,hy,_,hl,hu⟩ := key_inequalities hθ hk hkn hp h h'
  exact power_comparison hp hpk hx hy (hl.trans hu)

theorem power_equal (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 1 < p) (hpk : p < k+1)
    (h : PrescribedCap θ k p Φ Γ K ν) (h' : PrescribedCap θ k p Φ Λ P N) :
    powerIntegral θ p Φ (capSupport θ Γ ν) = powerIntegral θ p Φ (capSupport θ Λ N) ∧
      powerIntegral θ p Φ (capSupport θ Γ ν) =
        crossIntegral θ p Φ (capSupport θ Λ N) (capSupport θ Γ ν) := by
  have he := le_antisymm (power_order hθ hk hkn hp hpk h h') (power_order hθ hk hkn hp hpk h' h)
  obtain ⟨hx,_,_,hl,hu⟩ := key_inequalities hθ hk hkn hp h h'
  rw [← he,← Real.rpow_add hx,show (k:ℝ)/(k+1)+1/(k+1) = 1 by field_simp,Real.rpow_one] at hl
  rw [← he,← Real.rpow_add hx,show 1/p + (p-1)/p = 1 by
    have := zero_lt_one.trans hp
    field_simp
    ring,Real.rpow_one] at hu
  exact ⟨he,hl.antisymm hu⟩

/-- Equality in Hölder's inequality identifies the supports without an evenness assumption. -/
theorem prescribed_unique (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 1 < p) (hpk : p < k+1)
    (h : PrescribedCap θ k p Φ Γ K ν) (h' : PrescribedCap θ k p Φ Λ P N) :
    EqOn (capSupport θ Γ ν) (capSupport θ Λ N) (unitCap n θ) ∧
      Γ = Λ ∧ K = P ∧ EqOn ν N Γ := by
  have hn : 0 < n := by omega
  obtain ⟨u,hu,_,_,_,ha,hs⟩ := h.chart hn hθ hkn
  obtain ⟨v,hv,_,_,_,hb,ht⟩ := h'.chart hn hθ hkn
  have h₁ : Solves (Real.tan θ) k p (pull θ Φ) u := by
    simpa only [lift_support] using hs.solves hn hθ hkn
  have h₂ : Solves (Real.tan θ) k p (pull θ Φ) v := by
    simpa only [lift_support] using ht.solves hn hθ hkn
  obtain ⟨he,hc⟩ := power_equal hθ hk hkn hp hpk h h'
  have hu' := power_equality hp hkn h₁ h₂ hθ.tan_pos (cross_pairing hθ hkn h ha hu hb.value)
    ((cross_self (of_acute hθ) h.positive).symm.trans (cross_pairing hθ hkn h ha hu ha.value))
    ((cross_self (of_acute hθ) h'.positive).symm.trans (cross_pairing hθ hkn h' hb hv hb.value))
    he hc.le
  have he' : EqOn (capSupport θ Γ ν) (capSupport θ Λ N) (unitCap n θ) := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    exact (ha.value hx).symm.trans ((congrArg (· / w x) (hu' hx)).trans (hb.value hx))
  exact ⟨he',support_determines h.surface h'.surface (of_acute hθ) hn he'⟩


end Wide

end CapillaryLp

