import CapillaryLp.MomentYoung
import CapillaryLp.DiskIntegralUpper

/-! # Uniform bounds for the moments in Lemma 3.1, including q = 1 -/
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

theorem uniform_moments (hθ : Angle θ) (hk : 1 ≤ k) (hp : p < k+1) (hq : Q ∈ Icc 1 p)
    (hc : ContinuousOn σ (unitCap n θ)) (hs : ∀ q ∈ unitCap n θ, 0 < σ q)
    (hC : 1 ≤ C) (h : moment θ σ (alpha k Q) ≤ C * moment θ σ (Q-1)) :
    moment θ σ (Q-1) ≤ capMass n θ * C ^ powerBound k p ∧
      moment θ σ (alpha k Q) ≤ C * (capMass n θ * C ^ powerBound k p) := by
  obtain ⟨_,hg,_,he⟩ := powers hk hp hq
  have hm : 0 ≤ capMass n θ := measureReal_nonneg
  have hC' := zero_lt_one.trans_le hC
  suffices hh : moment θ σ (Q-1) ≤ capMass n θ * C ^ powerBound k p from
    ⟨hh,h.trans (mul_le_mul_of_nonneg_left hh hC'.le)⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hC he) hm)
  rcases (sub_nonneg.mpr hq.1).eq_or_lt with hz|hh
  · rw [← hz,moment_zero,zero_div,Real.rpow_zero,mul_one]
  exact young_comparison (div_pos hh (sub_pos.mpr hg)) hC' h
    (fun _ ht => moment_young hθ hc hs hh hg ht)

theorem first_moment (hθ : Angle θ) (hc : ContinuousOn σ (unitCap n θ))
    (hs : ∀ q ∈ unitCap n θ, 0 < σ q) (ha : 1 ≤ α) :
    capIntegral θ σ ≤ capMass n θ + moment θ σ α := by
  have hf : ContinuousOn (fun q => σ q ^ α) (unitCap n θ) :=
    hc.rpow_const (fun _ hq => Or.inl (hs _ hq).ne')
  have ho : ContinuousOn (fun _ : E (n+1) => (1:ℝ)) (unitCap n θ) := continuousOn_const
  have he := integral_mono hθ hc (ho.add hf) (fun q hq => by
    change σ q ≤ 1 + σ q ^ α
    rcases le_total (σ q) 1 with h|h
    · exact h.trans (le_add_of_nonneg_right (Real.rpow_pos_of_pos (hs _ hq) _).le)
    · exact (Real.self_le_rpow_of_one_le h ha).trans (le_add_of_nonneg_left zero_le_one))
  simp only [capIntegral,Pi.add_apply,integral_add (integrable_on_cap hθ ho)
    (integrable_on_cap hθ hf),setIntegral_const,smul_eq_mul,mul_one] at he
  exact he

theorem moment_chart (hθ : Acute θ)
    (hu : EqOn (support u) (pull θ σ) (disk n (Real.tan θ))) (a : ℝ) :
    moment θ σ a = supportMoment (Real.tan θ) u a := by
  rw [moment,capIntegral_chart hθ]
  refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
  rw [hu hx]
  rfl

theorem uniform_first (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : p < k+1)
    (hl : 0 < l) (H : ℝ) :
    ∃ B : ℝ, ∀ (Γ : Set (E (n+1))) K ν Φ Q,
      PrescribedCap θ k Q Φ Γ K ν → BoundedOnCap θ l H Φ → Q ∈ Icc 1 p →
      capIntegral θ (capSupport θ Γ ν) ≤ B := by
  let C := max 1 (momentFactor n k l H)
  let Y := sphericalMass n (Real.tan θ)
  refine ⟨max 1 (C * (Y * C ^ powerBound k p)) * max 1 Y,?_⟩
  intro Γ K ν Φ Q h hΦ hq
  obtain ⟨u,hu,_,he,_⟩ := h.solves (by omega) hθ hkn
  have hm := (moment_comparison hθ hk hkn hl h hΦ).trans
    (mul_le_mul_of_nonneg_right (le_max_right 1 _)
      (moment_nonneg (of_acute hθ) h.positive _))
  rw [moment_chart hθ he,moment_chart hθ he] at hm
  have hb := hu.first_moment (powers hk hp hq).1 (hu.uniform_moments hk hp hq (le_max_left _ _) hm).2
  rw [← moment_chart hθ he,moment] at hb
  simpa only [Real.rpow_one] using hb

end Wide

end CapillaryLp
