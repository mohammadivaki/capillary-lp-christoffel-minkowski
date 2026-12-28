import CapillaryLp.MomentBounds

/-! # The uniform upper estimate from the first moment of the support -/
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

theorem capIntegral_support (hθ : Acute θ) (hu : AffineSupport θ σ u) :
    capIntegral θ σ = ∫ x in disk n (Real.tan θ), u x * (Hess w x).det := by
  rw [capIntegral_chart hθ]
  refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
  rw [← hu.value hx,sphericalDensity,support]
  field_simp [(w_pos x).ne']

theorem support_from_integral (hn : 0 < n) (hθ : Acute θ) :
    ∃ c > 0, ∀ {σ : E (n+1) → ℝ} {u : E n → ℝ}, AffineSupport θ σ u →
      Cap (Real.tan θ) u → Positive (Real.tan θ) u →
      ∀ q ∈ unitCap n θ, σ q ≤ capIntegral θ σ / c := by
  let R := Real.tan θ
  have hr : 0 < R := hθ.tan_pos
  obtain ⟨d,hd,_,he⟩ := cont_lower hr (det_w_cont n R) (fun x _ => (Hess_w_pos x).det_pos)
  have hv := ballVol_pos n (show 0 < R/8 by positivity)
  have hc : 0 < ballVol n (R/8) * (d/4) := by positivity
  refine ⟨_,hc,?_⟩
  intro σ u h hu hp q hq
  obtain ⟨x,hx,hm⟩ := hu.norm_max hr
  obtain ⟨y,hy,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  change pull θ σ y ≤ _
  rw [← h.value hy,capIntegral_support hθ h]
  refine ((div_le_self (hp _ hy).le (one_le_w y)).trans (hm y hy)).trans
    ((le_div_iff₀ hc).mpr ?_)
  rw [show u x * (ballVol n (R/8) * (d/4)) = ballVol n (R/8) * (u x/4 * d) by ring]
  refine integral_lower (hu.reg.cont.mul (det_w_cont n R))
    (fun z hz => (mul_pos (hp _ hz) (Hess_w_pos z).det_pos).le)
    ((CapillaryLp.patch_subset hx).trans (half_subset n hr)) ?_
  intro z hz
  have hz' := half_subset n hr (CapillaryLp.patch_subset hx hz)
  exact mul_le_mul (hu.patch hn hr hx hm hz) (he _ hz') hd.le (hp _ hz').le

theorem lemma_3_1_integral (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (H : ℝ) :
    ∃ M : ℝ, 1 < M ∧ ∀ (Γ : Set (E (n+1))) K ν Φ Q,
      PrescribedCap θ k Q Φ Γ K ν → BoundedOnCap θ l H Φ → Q ∈ Icc 1 p →
      ∀ q ∈ unitCap n θ, capSupport θ Γ ν q ≤ M := by
  have hn : 0 < n := by omega
  obtain ⟨B,hB⟩ := uniform_first hθ hk hkn hp hl H
  obtain ⟨c,hc,he⟩ := support_from_integral hn hθ
  refine ⟨max 2 (B/c),lt_max_of_lt_left (by norm_num),?_⟩
  intro Γ K ν Φ Q h hΦ hq q hq'
  obtain ⟨u,hu,_,_,_,ha,hs⟩ := h.chart hn hθ hkn
  have hp' : Positive (Real.tan θ) u := by
    simpa only [lift_support] using (hs.solves hn hθ hkn).pos
  exact ((he ha hu hp' q hq').trans
    (div_le_div_of_nonneg_right (hB _ _ _ _ _ h hΦ hq) hc.le)).trans (le_max_right _ _)


end Wide

end CapillaryLp

