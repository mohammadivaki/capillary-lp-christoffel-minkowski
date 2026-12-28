import CapillaryLp.HolderComparison

/-! # The two integral inequalities in Section 6 -/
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

def powerIntegral (θ p : ℝ) (Φ σ : E (n+1) → ℝ) :=
  capIntegral θ (fun q => σ q ^ p * Φ q)

def crossIntegral (θ p : ℝ) (Φ τ σ : E (n+1) → ℝ) :=
  capIntegral θ (fun q => τ q * σ q ^ (p-1) * Φ q)

theorem cross_self (hθ : Angle θ) (hs : ∀ q ∈ unitCap n θ, 0 < σ q) :
    crossIntegral θ p Φ σ σ = powerIntegral θ p Φ σ := by
  refine integral_congr hθ (fun q hq => ?_)
  rw [mul_comm (σ q),← Real.rpow_add_one (hs q hq).ne',sub_add_cancel]

theorem cross_pairing (hθ : Acute θ) (hkn : k ≤ n)
    (h : PrescribedCap θ k p Φ Γ K ν) (ha : AffineSupport θ (capSupport θ Γ ν) u)
    (hu : Cap (Real.tan θ) u) (hv : EqOn (support v) (pull θ τ) (disk n (Real.tan θ))) :
    crossIntegral θ p Φ τ (capSupport θ Γ ν) =
      (n.choose k:ℝ) * pairing (Real.tan θ) k v u := by
  rw [← integral_pairing hθ hkn ha hu.reg hv]
  refine integral_congr (of_acute hθ) (fun q hq => ?_)
  rw [h.sigma_value hq,mul_assoc]

theorem pairing_inequalities (hn : 0 < n) (hR : 0 < R) (hkn : k ≤ n)
    (hp : 1 < p) (hu : Solves R k p φ u) (hv : Solves R k p φ v)
    (h : A = (n.choose k:ℝ) * pairing R k v u)
    (hx : X = (n.choose k:ℝ) * pairing R k u u)
    (hy : Y = (n.choose k:ℝ) * pairing R k v v) :
    0 < X ∧ 0 < Y ∧ 0 < A ∧
    X^((k:ℝ)/(k+1)) * Y^(1/((k:ℝ)+1)) ≤ A ∧ A ≤ Y^(1/p) * X^((p-1)/p) := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hx' : 0 < X := hx.symm ▸ mul_pos hc (pairing_pos hn hR hu.cap hu.cap hu.pos hu.pos hkn)
  have hy' : 0 < Y := hy.symm ▸ mul_pos hc (pairing_pos hn hR hv.cap hv.cap hv.pos hv.pos hkn)
  have ha : 0 < A := h.symm ▸ mul_pos hc (pairing_pos hn hR hu.cap hv.cap hu.pos hv.pos hkn)
  refine ⟨hx',hy',ha,power_lower hx' hy' ha ?_,power_upper hp hx' hy' ?_⟩
  · have he := pairing_af hn hR hu.cap hv.cap hu.pos hv.pos hkn
    rw [hx,hy,h,mul_pow,mul_pow,pow_succ (n.choose k:ℝ)]
    convert mul_le_mul_of_nonneg_left he
      (show 0 ≤ (n.choose k:ℝ)^k * (n.choose k:ℝ) by positivity) using 1
    ring
  · intro t ht
    have he := (pairing_young hR hu.cap hv.cap hu.pos hv.pos (sub_pos.mpr hp)
      (fun _ hx => (hu.density hkn hx).trans (hv.density hkn hx).symm) ht).1
    rw [sub_add_cancel] at he
    rw [hx,hy,h]
    convert mul_le_mul_of_nonneg_left he hc.le using 1 <;> ring

theorem key_inequalities (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 1 < p)
    (h : PrescribedCap θ k p Φ Γ K ν) (h' : PrescribedCap θ k p Φ Λ P N) :
    let X := powerIntegral θ p Φ (capSupport θ Γ ν)
    let Y := powerIntegral θ p Φ (capSupport θ Λ N)
    let A := crossIntegral θ p Φ (capSupport θ Λ N) (capSupport θ Γ ν)
    0 < X ∧ 0 < Y ∧ 0 < A ∧
    X^((k:ℝ)/(k+1)) * Y^(1/((k:ℝ)+1)) ≤ A ∧ A ≤ Y^(1/p) * X^((p-1)/p) := by
  have hn : 0 < n := by omega
  obtain ⟨u,hu,_,_,_,ha,hs⟩ := h.chart hn hθ hkn
  obtain ⟨v,hv,_,_,_,hb,ht⟩ := h'.chart hn hθ hkn
  have h₁ : Solves (Real.tan θ) k p (pull θ Φ) u := by
    simpa only [lift_support] using hs.solves hn hθ hkn
  have h₂ : Solves (Real.tan θ) k p (pull θ Φ) v := by
    simpa only [lift_support] using ht.solves hn hθ hkn
  exact pairing_inequalities hn hθ.tan_pos hkn hp h₁ h₂ (cross_pairing hθ hkn h ha hu hb.value)
    ((cross_self (of_acute hθ) h.positive).symm.trans (cross_pairing hθ hkn h ha hu ha.value))
    ((cross_self (of_acute hθ) h'.positive).symm.trans (cross_pairing hθ hkn h' hb hv hb.value))


end Wide

end CapillaryLp

