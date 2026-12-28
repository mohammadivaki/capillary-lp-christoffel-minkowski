import CapillaryLp.RoundMaclaurin

/-! # The integral inequalities (IBP-q) and (alpha-beta-q) -/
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

def moment (θ : ℝ) (σ : E (n+1) → ℝ) (α : ℝ) := capIntegral θ (fun q => σ q ^ α)

theorem PrescribedCap.pow_cont (h : PrescribedCap θ k Q Φ Γ K ν) (hθ : Angle θ) (a : ℝ) :
    ContinuousOn (fun q => capSupport θ Γ ν q ^ a) (unitCap n θ) :=
  (support_smooth h.surface hθ).continuousOn.rpow_const (fun q hq => Or.inl (h.positive q hq).ne')

theorem PrescribedCap.datum_positive (h : PrescribedCap θ k Q Φ Γ K ν)
    (hθ : Angle θ) (hkn : k ≤ n) (hq : q ∈ unitCap n θ) : 0 < Φ q := by
  have hc : IsCapSupport θ (capSupport θ Γ ν) := ⟨Γ,K,ν,h.surface,fun _ _ => rfl⟩
  rw [← h.equation _ hq]
  exact mul_pos (Real.rpow_pos_of_pos (h.positive _ hq) _) (hc.roundSigma_pos hθ hkn hq)

theorem PrescribedCap.datum_pow_cont (h : PrescribedCap θ k Q Φ Γ K ν)
    (hθ : Angle θ) (hkn : k ≤ n) (a : ℝ) :
    ContinuousOn (fun q => Φ q ^ a) (unitCap n θ) :=
  (h.cont hθ).rpow_const (fun _ hq => Or.inl (h.datum_positive hθ hkn hq).ne')

theorem ibp_q (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : PrescribedCap θ k Q Φ Γ K ν) :
    maclaurinFactor n k * capIntegral θ
        (fun q => capSupport θ Γ ν q ^ alpha k Q * Φ q ^ fraction k) ≤
      capIntegral θ (fun q => capSupport θ Γ ν q * roundSigma θ (k-1) (capSupport θ Γ ν) q) ∧
    capIntegral θ (fun q => capSupport θ Γ ν q * roundSigma θ (k-1) (capSupport θ Γ ν) q) =
      ((n.choose (k-1):ℝ) / n.choose k) *
        capIntegral θ (fun q => weight θ q * (capSupport θ Γ ν q ^ (Q-1) * Φ q)) := by
  have ha := of_acute hθ
  have hs : IsCapSupport θ (capSupport θ Γ ν) := ⟨Γ,K,ν,h.surface,fun _ _ => rfl⟩
  constructor
  · have hh := integral_mono ha
      (continuousOn_const.mul ((h.pow_cont ha (alpha k Q)).mul (h.datum_pow_cont ha hkn (fraction k))))
      ((support_smooth h.surface ha).continuousOn.mul (hs.roundSigma_cont ha (k-1)))
      (fun _ hq => pointwise_ibp ha hk hkn h hq)
    simp only [capIntegral,Pi.mul_apply,integral_const_mul] at hh
    exact hh
  · rw [integration_by_parts hθ hk hkn h]
    exact congrArg (_ * ·) (integral_congr ha (fun _ hq => by rw [h.sigma_value hq]))

def momentFactor (n k : ℕ) (l H : ℝ) :=
  ((n.choose (k-1):ℝ) / n.choose k * H) / (maclaurinFactor n k * l ^ fraction k)

theorem moment_comparison (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hl : 0 < l) (h : PrescribedCap θ k Q Φ Γ K ν) (hΦ : BoundedOnCap θ l H Φ) :
    moment θ (capSupport θ Γ ν) (alpha k Q) ≤ momentFactor n k l H *
      moment θ (capSupport θ Γ ν) (Q-1) := by
  have ha := of_acute hθ
  let s := capSupport θ Γ ν
  have hu : l ^ fraction k * moment θ s (alpha k Q) ≤
      capIntegral θ (fun q => s q ^ alpha k Q * Φ q ^ fraction k) := by
    have hh := integral_mono ha
      ((h.pow_cont ha (alpha k Q)).mul_const (l ^ fraction k))
      ((h.pow_cont ha (alpha k Q)).mul (h.datum_pow_cont ha hkn (fraction k)))
      (fun q hq => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hl.le (hΦ q hq).1 (fraction_nonneg k))
        (Real.rpow_pos_of_pos (h.positive _ hq) _).le)
    unfold capIntegral at hh
    rw [integral_mul_const,mul_comm _ (l ^ fraction k)] at hh
    exact hh
  have hv : capIntegral θ (fun q => weight θ q * (s q ^ (Q-1) * Φ q)) ≤
      H * moment θ s (Q-1) := by
    have hh := integral_mono ha
      ((weight_cont n θ).continuousOn.mul ((h.pow_cont ha (Q-1)).mul (h.cont ha)))
      ((h.pow_cont ha (Q-1)).mul_const H) (fun q hq => by
        have hp := Real.rpow_pos_of_pos (h.positive q hq) (Q-1)
        exact (mul_le_of_le_one_left (mul_pos hp (h.datum_positive ha hkn hq)).le
          (weight_le_one hθ hq)).trans (mul_le_mul_of_nonneg_left (hΦ q hq).2 hp.le))
    unfold capIntegral at hh
    rw [integral_mul_const,mul_comm _ H] at hh
    exact hh
  obtain ⟨hi,he⟩ := ibp_q hθ hk hkn h
  have hp := maclaurinFactor_pos hkn
  rw [he] at hi
  rw [momentFactor,div_mul_eq_mul_div,le_div_iff₀ (mul_pos hp (Real.rpow_pos_of_pos hl _)),
    mul_comm,mul_assoc,mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu hp.le).trans
    (hi.trans (mul_le_mul_of_nonneg_left hv (by positivity)))


end Wide

end CapillaryLp

