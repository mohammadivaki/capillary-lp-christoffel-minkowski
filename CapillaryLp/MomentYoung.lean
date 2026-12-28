import CapillaryLp.CapMoments

/-! # Hölder's inequality and its consequence for two moments of the support -/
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

theorem young_holder (ha : 0 < d) (hx : 0 < X) (hy : 0 < Y)
    (h : ∀ t : ℝ, 0 < t → (d+1)*t * A ≤ d*X + t^(d+1)*Y) :
    A ≤ Y^(1/(d+1)) * X^(d/(d+1)) := by
  let t := (X/Y) ^ (d+1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have he : t^(d+1) * Y = X := by
    unfold t
    rw [Real.rpow_inv_rpow (by positivity) (by positivity),div_mul_cancel₀ _ hy.ne']
  have hh := h t ht
  rw [he] at hh
  have hu : t*A ≤ X := le_of_mul_le_mul_left (by linarith) (by positivity : 0 < d+1)
  apply le_of_mul_le_mul_left _ ht
  refine hu.trans_eq ?_
  rw [show t = X ^ (d+1)⁻¹ / Y ^ (d+1)⁻¹ from Real.div_rpow hx.le hy.le _,
    one_div,← mul_assoc,div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy _).ne',
    ← Real.rpow_add hx,show (d+1)⁻¹ + d/(d+1) = 1 by field_simp; ring, Real.rpow_one]

theorem young_comparison (ha : 0 < d) (hc : 0 < C) (hxy : X ≤ C * A)
    (h : ∀ t : ℝ, 0 < t → (d+1)*t * A ≤ d * X + t^(d+1)*Y) :
    A ≤ Y * C^d := by
  apply le_of_mul_le_mul_left _ hc
  have he := h C hc
  rw [Real.rpow_add_one hc.ne'] at he
  linarith only [he,mul_le_mul_of_nonneg_left hxy ha.le]

theorem young_powers (hb : 0 < β) (ha : β < α) (hx : 0 < X) (ht : 0 < t) :
    (β/(α-β)+1)*t*X^β ≤ β/(α-β)*X^α + t^(β/(α-β)+1) := by
  have hd := sub_pos.mpr ha
  have h := young_le (div_pos hb hd) (Real.rpow_pos_of_pos hx (α-β)) ht
  have hs : (X^(α-β))^(β/(α-β)) = X^β := by
    rw [← Real.rpow_mul hx.le,mul_div_cancel₀ _ hd.ne']
  rw [hs,mul_assoc (β/(α-β)),← Real.rpow_add hx,sub_add_cancel] at h
  rwa [Real.rpow_add_one ht.ne',mul_comm (t ^ (β/(α-β)))]

def capMass (n : ℕ) (θ : ℝ) := (μHE[n] : Measure (E (n+1))).real (unitCap n θ)

theorem moment_young (hθ : Angle θ) (hc : ContinuousOn σ (unitCap n θ))
    (hp : ∀ q ∈ unitCap n θ, 0 < σ q) (hb : 0 < β) (ha : β < α) (ht : 0 < t) :
    (β/(α-β)+1)*t * moment θ σ β ≤
      β/(α-β) * moment θ σ α + t^(β/(α-β)+1) * capMass n θ := by
  let d := β/(α-β)
  have he (r : ℝ) : ContinuousOn (fun q => σ q ^ r) (unitCap n θ) :=
    hc.rpow_const (fun _ hq => Or.inl (hp _ hq).ne')
  have hf : ContinuousOn (fun q => (d+1)*t * σ q ^ β) (unitCap n θ) :=
    continuousOn_const.mul (he _)
  have hg : ContinuousOn (fun q => d * σ q ^ α) (unitCap n θ) :=
    continuousOn_const.mul (he _)
  have hk : ContinuousOn (fun _ : E (n+1) => t^(d+1)) (unitCap n θ) := continuousOn_const
  have hh := integral_mono hθ hf (hg.add hk) (fun _ hq => young_powers hb ha (hp _ hq) ht)
  simp only [capIntegral,Pi.add_apply,integral_add (integrable_on_cap hθ hg) (integrable_on_cap hθ hk),
    integral_const_mul,setIntegral_const,smul_eq_mul] at hh
  rw [mul_comm (t ^ _)]
  exact hh

theorem moment_nonneg (hθ : Angle θ) (hp : ∀ q ∈ unitCap n θ, 0 < σ q) (a : ℝ) :
    0 ≤ moment θ σ a :=
  setIntegral_nonneg (unitCap_compact _ hθ).measurableSet
    (fun _ hq => (Real.rpow_pos_of_pos (hp _ hq) a).le)

theorem moment_zero (n : ℕ) (θ : ℝ) (σ : E (n+1) → ℝ) :
    moment θ σ 0 = capMass n θ := by
  simp [moment,capIntegral,capMass]


end Wide

end CapillaryLp

