import CapillaryLp.ReflectedSequence
import CapillaryLp.IntegralUpper
import CapillaryLp.PrescribedHeight

/-! # Theorem 3.11 by reflection, weak convergence and the subspace formula -/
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

open scoped ENNReal

theorem PrescribedCap.weighted (h : PrescribedCap θ k Q Φ Γ K ν) (hn : 0 < n)
    (hθ : Acute θ) (hk : k ≤ n) (hs : W ⊆ normalCap n (Real.tan θ)) (hw : MeasurableSet W) :
    (∫⁻ q in W, ENNReal.ofReal ((Double.reflected K).innerSupportFun q ^ (1-Q))
      ∂areaMeasure (Double.reflected K) k) =
        ∫⁻ q in W, ENNReal.ofReal (Φ (shiftDown (Real.tan θ) q) / n.choose k) ∂μHE[n] := by
  obtain ⟨u,hu,_,_,_,rfl⟩ := h.solves hn hθ hk
  have ht : W ⊆ sphere 0 1 := by
    intro q hq
    exact mem_sphere_zero_iff_norm.mpr ((mem_normalCap hθ).mp (hs hq)).1
  rw [Double.prescribed hk hu (Double.reflected_patch hn hθ.tan_pos hu.cap) hs hw,
    angular_hausdorff,finrank_euclideanSpace_fin,Nat.add_sub_cancel,
    Measure.restrict_restrict hw,inter_eq_left.mpr ht]
  apply setLIntegral_congr_fun hw
  intro q hq
  obtain ⟨x,_,rfl⟩ := hs hq
  change ENNReal.ofReal (Φ (zeta (Real.tan θ)
    (coordinates (Real.tan θ) (zeta (Real.tan θ) x))) / _) = _
  rw [coordinates_zeta]
  rfl

theorem theorem_3_11_reflection (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (hH : 0 < H) :
    ∃ δ M : ℝ, 0 < δ ∧ 1 < M ∧ ∀ (Γ : Set (E (n+1))) K ν Φ Q,
      PrescribedCap θ k Q Φ Γ K ν → EvenSurface Γ → BoundedOnCap θ l H Φ →
      Q ∈ Icc 1 p → HeightBounds θ δ M Γ ν := by
  have hn : 0 < n := by omega
  obtain ⟨δ,hδ,hd⟩ := Double.positive_height hθ hk hkn hp hl hH
  obtain ⟨M,hM,hm⟩ := lemma_3_1_integral hθ hk hkn hp hl H
  refine ⟨δ,M,hδ,hM,fun Γ K ν Φ Q h he hΦ hQ => ?_⟩
  obtain ⟨u,hu,_,_,_,ha,hs⟩ := h.chart hn hθ hkn
  have hev : EvenOn (Real.tan θ) u := by simpa only [lift_support] using hs.even he
  have hf : Solves (Real.tan θ) k Q (pull θ Φ) u := by
    simpa only [lift_support] using hs.solves hn hθ hkn
  have h0 := hd u _ _ hf hev (hΦ.pull hθ) hQ
  refine ⟨_,hs.support.height hθ.tan_pos,by simpa [support] using h0,fun q hq =>
    ⟨?_,hm _ _ _ _ _ h hΦ hQ q hq⟩⟩
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  change δ * Real.cos θ ≤ pull θ (capSupport θ Γ ν) x
  rw [← ha.value hx,← Real.inv_sqrt_one_add_tan_sq hθ.cos_pos,← div_eq_mul_inv]
  exact div_le_div₀ (hf.pos _ hx).le (h0.trans (hu.pole_min hev hx)) (w_pos x) (w_le hx)


end Wide

end CapillaryLp

