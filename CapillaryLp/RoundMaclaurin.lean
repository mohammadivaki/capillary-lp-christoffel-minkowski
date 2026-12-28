import CapillaryLp.CapPairing
import CapillaryLp.Maclaurin

/-! # The two consecutive curvature polynomials in Lemma 3.1 -/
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

def fraction (k : ℕ) := ((k-1:ℕ):ℝ) / k
def alpha (k : ℕ) (Q : ℝ) := 1 + fraction k * (Q-1)
def maclaurinFactor (n k : ℕ) := (n.choose (k-1):ℝ) * (n.choose k:ℝ) ^ (-fraction k)

theorem fraction_nonneg (k : ℕ) : 0 ≤ fraction k := by unfold fraction; positivity

theorem maclaurinFactor_pos (hkn : k ≤ n) : 0 < maclaurinFactor n k := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hc' : 0 < (n.choose (k-1):ℝ) := by exact_mod_cast Nat.choose_pos (show k-1 ≤ n by omega)
  unfold maclaurinFactor
  positivity

theorem normalized_maclaurin {A B : Mat n} (ha : A.PosDef) (hb : B.PosDef)
    (hk : 1 ≤ k) (hkn : k ≤ n) :
    (md k A B / B.det) ^ fraction k ≤ md (k-1) A B / B.det := by
  have hm := md_maclaurin ha hb hk hkn (show k-1 ≤ k by omega)
  rw [show k-(k-1) = 1 by omega,pow_one] at hm
  have hd := hb.det_pos
  have hp := md_pos ha hb k
  have hc : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  apply le_of_pow_le_pow_left₀ (show k ≠ 0 by omega) (div_pos (md_pos ha hb _) hd).le
  rw [← Real.rpow_mul_natCast (by positivity),fraction,div_mul_cancel₀ _ hc.ne',
    Real.rpow_natCast,div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := mul_le_mul_of_nonneg_right hm (pow_nonneg hd.le (k-1))
  rw [show B.det^k = B.det * B.det^(k-1) by rw [← pow_succ',Nat.sub_add_cancel hk]]
  exact le_trans (le_of_eq (by ring)) he

theorem round_maclaurin (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : CapillarySurface θ Γ K ν) (hq : q ∈ unitCap n θ) :
    maclaurinFactor n k * roundSigma θ k (capSupport θ Γ ν) q ^ fraction k ≤
      roundSigma θ (k-1) (capSupport θ Γ ν) q := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have ha := radiiMatrix_pos h hθ hq
  have hb := metricMatrix_pos θ q
  have hp := div_pos (md_pos ha hb k) hb.det_pos
  rw [roundSigma,roundSigma,mul_div_assoc,mul_div_assoc,maclaurinFactor,
    Real.mul_rpow hc.le hp.le,Real.rpow_neg hc.le]
  have hr := Real.rpow_pos_of_pos hc (fraction k)
  simp only [← mul_assoc,inv_mul_cancel_right₀ hr.ne']
  exact mul_le_mul_of_nonneg_left (normalized_maclaurin ha hb hk hkn) (by positivity)

theorem pointwise_ibp (hθ : Angle θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : PrescribedCap θ k Q Φ Γ K ν) (hq : q ∈ unitCap n θ) :
    maclaurinFactor n k * (capSupport θ Γ ν q ^ alpha k Q * Φ q ^ fraction k) ≤
      capSupport θ Γ ν q * roundSigma θ (k-1) (capSupport θ Γ ν) q := by
  have hs := h.positive q hq
  have hp : 0 < Φ q := by
    rw [← h.equation q hq]
    have hu : IsCapSupport θ (capSupport θ Γ ν) := ⟨Γ,K,ν,h.surface,fun _ _ => rfl⟩
    exact mul_pos (Real.rpow_pos_of_pos hs _) (hu.roundSigma_pos hθ hkn hq)
  have he := mul_le_mul_of_nonneg_left (round_maclaurin hθ hk hkn h.surface hq) hs.le
  rw [h.sigma_value hq,Real.mul_rpow (Real.rpow_pos_of_pos hs _).le hp.le,
    ← Real.rpow_mul hs.le] at he
  rw [alpha,Real.rpow_add hs,Real.rpow_one,mul_comm (fraction k) (Q-1)]
  exact le_trans (le_of_eq (by ring)) he


end Wide

end CapillaryLp

