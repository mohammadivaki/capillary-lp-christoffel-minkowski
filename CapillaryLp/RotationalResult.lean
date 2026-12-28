import CapillaryLp.RotationalHeight
import CapillaryLp.IntegralUpper
import CapillaryLp.PrescribedCap

/-! # Theorem 3.4 with the constant from the quadratic barrier -/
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

def HeightBounds (θ δ M : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) :=
  ∃ h, IsGreatest ((fun q => ⟪q,vertical n⟫) '' Γ) h ∧ δ ≤ h ∧
    BoundedOnCap θ (δ * Real.cos θ) M (capSupport θ Γ ν)

theorem theorem_3_4_barrier (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hl' : l ≤ 1) (hH : 0 < H) :
    ∃ M : ℝ, 1 < M ∧ 0 < Rotation.heightConstant n k θ l H M p ∧
      ∀ (Γ : Set (E (n+1))) K ν Φ Q,
        PrescribedCap θ k Q Φ Γ K ν → RotationalSurface Γ → BoundedOnCap θ l H Φ →
        Q ∈ Icc 1 p → HeightBounds θ (Rotation.heightConstant n k θ l H M p) M Γ ν := by
  have hn : 0 < n := by omega
  obtain ⟨M,hM,hm⟩ := lemma_3_1_integral hθ hk hkn hp hl H
  refine ⟨M,hM,Rotation.heightConstant_pos hθ hkn hl hH hM.le p,?_⟩
  intro Γ K ν Φ Q h he hΦ hQ
  obtain ⟨u,hu,hs,hg,_,ha,hp'⟩ := h.chart hn hθ hkn
  have hf : Solves (Real.tan θ) k Q (pull θ Φ) u := by
    simpa only [lift_support] using hp'.solves hn hθ hkn
  have hev : EvenOn (Real.tan θ) u := by simpa only [lift_support] using hp'.even he.even
  have hb (x : E n) (hx : x ∈ disk n (Real.tan θ)) : support u x ≤ M :=
    (ha.value hx).le.trans (hm _ _ _ _ _ h hΦ hQ _ ((zeta_bijective n hθ).mapsTo hx))
  have h0 := Rotation.explicit_height hθ hk hkn hp hl hl' hH hM.le hQ hf hs
    (hg ▸ he) (hΦ.pull hθ) hb
  refine ⟨_,hp'.support.height hθ.tan_pos,by simpa [support] using h0,fun q hq =>
    ⟨?_,hm _ _ _ _ _ h hΦ hQ q hq⟩⟩
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  change _ ≤ pull θ (capSupport θ Γ ν) x
  rw [← ha.value hx,← Real.inv_sqrt_one_add_tan_sq hθ.cos_pos,← div_eq_mul_inv]
  exact div_le_div₀ (hf.pos _ hx).le (h0.trans (hu.pole_min hev hx)) (w_pos x) (w_le hx)


end Wide

end CapillaryLp

