import CapillaryLp.MomentYoung

/-! # The two exponents in the uniqueness argument -/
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

theorem power_lower (hx : 0 < X) (hy : 0 < Y) (ha : 0 < A) (he : X^k * Y ≤ A^(k+1)) :
    X^((k:ℝ)/(k+1)) * Y^(1/((k:ℝ)+1)) ≤ A := by
  apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero k) ha.le
  rw [mul_pow,← Real.rpow_mul_natCast hx.le,← Real.rpow_mul_natCast hy.le,
    Nat.cast_succ,div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity),
    Real.rpow_natCast,Real.rpow_one]
  exact he

theorem power_upper (hp : 1 < p) (hx : 0 < X) (hy : 0 < Y)
    (he : ∀ t : ℝ, 0 < t → p*t*A ≤ (p-1)*X + t^p*Y) :
    A ≤ Y^(1/p) * X^((p-1)/p) := by
  have hh := young_holder (A:=A) (sub_pos.mpr hp) hx hy
    (fun t ht => by rw [sub_add_cancel]; exact he t ht)
  rwa [sub_add_cancel] at hh

theorem power_comparison (hp : 1 < p) (hpk : p < k+1) (hx : 0 < X) (hy : 0 < Y)
    (h : X^((k:ℝ)/(k+1)) * Y^(1/((k:ℝ)+1)) ≤ Y^(1/p) * X^((p-1)/p)) :
    X ≤ Y := by
  have hp' := zero_lt_one.trans hp
  have hd : (p-k-1)/(p*(k+1)) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by positivity)
  apply (Real.rpow_le_rpow_iff_of_neg hy hx hd).mp
  have hy' : (p-k-1)/(p*(k+1)) = 1/((k:ℝ)+1) - 1/p := by field_simp; ring
  have hx' : (p-k-1)/(p*(k+1)) = (p-1)/p - (k:ℝ)/(k+1) := by field_simp; ring
  calc
    Y ^ ((p-k-1)/(p*(k+1))) = Y ^ (1/((k:ℝ)+1)) / Y ^ (1/p) := by
      rw [hy',Real.rpow_sub hy]
    _ ≤ X ^ ((p-1)/p) / X ^ ((k:ℝ)/(k+1)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm,mul_comm (X^((p-1)/p))]
      exact h
    _ = X ^ ((p-k-1)/(p*(k+1))) := by rw [hx',Real.rpow_sub hx]

theorem power_equality (hp : 1 < p) (hk : k ≤ n)
    (hu : Solves R k p φ u) (hv : Solves R k p φ v) (hR : 0 < R)
    (h : A = (n.choose k:ℝ) * pairing R k v u)
    (hx : X = (n.choose k:ℝ) * pairing R k u u)
    (hy : Y = (n.choose k:ℝ) * pairing R k v v) (he : X = Y) (ha : X ≤ A) :
    EqOn u v (disk n R) := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  have hh := (mul_left_cancel₀ hc.ne' (hx.symm.trans (he.trans hy)))
  have ht := le_of_mul_le_mul_left ((hx.symm.le.trans ha).trans_eq h) hc
  obtain ⟨hl,heq⟩ := pairing_young hR hu.cap hv.cap hu.pos hv.pos (sub_pos.mpr hp)
    (fun _ hx => (hu.density hk hx).trans (hv.density hk hx).symm) zero_lt_one
  rw [← hh,Real.one_rpow,one_mul,mul_one] at hl heq
  rw [one_smul] at heq
  exact heq (hl.antisymm (by nlinarith))


end Wide

end CapillaryLp

