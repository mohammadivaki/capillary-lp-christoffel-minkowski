import CapillaryLp.HolderComparison
import CapillaryLp.WideClassical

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

/-- The first identity of the uniqueness proof, with the normalization of Definition 2.3. -/
theorem cross_capillaryVolume (hθ : Angle θ) (hkn : k ≤ n)
    (h : PrescribedCap θ k p Φ Γ K ν) (τ : E (n+1) → ℝ) :
    crossIntegral θ p Φ τ (capSupport θ Γ ν) =
      (n+1:ℝ) * (n.choose k:ℝ) *
        capillaryVolume θ τ (copies n k (capSupport θ Γ ν) (weight θ)) := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  rw [definition_2_3 hθ hkn,← mul_assoc,← integral_const_mul,crossIntegral,capIntegral]
  refine setIntegral_congr_fun (unitCap_compact n hθ).measurableSet fun q hq => ?_
  rw [h.sigma_value hq]
  field_simp

theorem cross_pairing_capillary (hn : 0 < n) (hθ : Acute θ) (hkn : k ≤ n)
    (h : PrescribedCap θ k p Φ Γ K ν) (h' : PrescribedCap θ k p Φ Λ P N)
    (hu : Cap (Real.tan θ) u) (hv : Cap (Real.tan θ) v) (hpv : Positive (Real.tan θ) v)
    (hK : K = solid (Real.tan θ) u) (hP : P = solid (Real.tan θ) v) :
    crossIntegral θ p Φ (capSupport θ Λ N) (capSupport θ Γ ν) =
      (n.choose k:ℝ) * pairing (Real.tan θ) k v u := by
  have hs : BodySupport θ (capSupport θ Λ N) P := ⟨_,_,h'.surface,fun _ _ => rfl⟩
  have ht (i : Fin n) : BodySupport θ (copies n k (capSupport θ Γ ν) (weight θ) i)
      (copies n k K (cutBall n θ) i) := by
    unfold copies
    split
    · exact ⟨_,_,h.surface,fun _ _ => rfl⟩
    exact ⟨_,_,unit_surface hn (of_acute hθ),fun _ hq =>
      (model_support hn (of_acute hθ) hq).symm⟩
  rw [cross_capillaryVolume (of_acute hθ) hkn h,capillaryVolume_eq hθ hn hs ht,
    pairing_mv hn hθ.tan_pos hu hv hpv hkn,hK,hP,cutBall_acute hn hθ,modelSolid,firstMV]
  ring

theorem pairing_lower_bound (hn : 0 < n) (hR : 0 < R) (hkn : k ≤ n)
    (hu : Solves R k p φ u) (hv : Solves R k p φ v)
    (h : A = (n.choose k:ℝ) * pairing R k v u)
    (hx : X = (n.choose k:ℝ) * pairing R k u u)
    (hy : Y = (n.choose k:ℝ) * pairing R k v v) :
    0 < X ∧ 0 < Y ∧ 0 < A ∧
    X^((k:ℝ)/(k+1)) * Y^(1/((k:ℝ)+1)) ≤ A := by
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have hx' : 0 < X := hx.symm ▸ mul_pos hc (pairing_pos hn hR hu.cap hu.cap hu.pos hu.pos hkn)
  have hy' : 0 < Y := hy.symm ▸ mul_pos hc (pairing_pos hn hR hv.cap hv.cap hv.pos hv.pos hkn)
  have ha : 0 < A := h.symm ▸ mul_pos hc (pairing_pos hn hR hu.cap hv.cap hu.pos hv.pos hkn)
  refine ⟨hx',hy',ha,power_lower hx' hy' ha ?_⟩
  have he := pairing_af hn hR hu.cap hv.cap hu.pos hv.pos hkn
  rw [hx,hy,h,mul_pow,mul_pow,pow_succ (n.choose k:ℝ)]
  convert mul_le_mul_of_nonneg_left he
    (show 0 ≤ (n.choose k:ℝ)^k * (n.choose k:ℝ) by positivity) using 1
  ring

theorem pairing_inequalities (hn : 0 < n) (hR : 0 < R) (hkn : k ≤ n)
    (hp : 1 < p) (hu : Solves R k p φ u) (hv : Solves R k p φ v)
    (h : A = (n.choose k:ℝ) * pairing R k v u)
    (hx : X = (n.choose k:ℝ) * pairing R k u u)
    (hy : Y = (n.choose k:ℝ) * pairing R k v v) :
    0 < X ∧ 0 < Y ∧ 0 < A ∧
    X^((k:ℝ)/(k+1)) * Y^(1/((k:ℝ)+1)) ≤ A ∧ A ≤ Y^(1/p) * X^((p-1)/p) := by
  obtain ⟨hx',hy',ha,hl⟩ := pairing_lower_bound hn hR hkn hu hv h hx hy
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  refine ⟨hx',hy',ha,hl,power_upper hp hx' hy' ?_⟩
  intro t ht
  have he := (pairing_young hR hu.cap hv.cap hu.pos hv.pos (sub_pos.mpr hp)
    (fun _ hx => (hu.density hkn hx).trans (hv.density hkn hx).symm) ht).1
  rw [sub_add_cancel] at he
  rw [hx,hy,h]
  convert mul_le_mul_of_nonneg_left he hc.le using 1 <;> ring
private theorem cap_memLp (hθ : Angle θ) (hf : ContinuousOn Φ (unitCap n θ)) (a : ℝ) :
    MemLp Φ (ENNReal.ofReal a) ((μHE[n] : Measure (E (n+1))).restrict (unitCap n θ)) := by
  let : IsFiniteMeasure ((μHE[n] : Measure (E (n+1))).restrict (unitCap n θ)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact unitCap_finite _ _⟩
  obtain ⟨C,hC⟩ := (unitCap_compact n hθ).exists_bound_of_continuousOn hf
  exact MemLp.of_bound (integrable_on_cap hθ hf).1 C
    ((ae_restrict_mem (unitCap_compact n hθ).measurableSet).mono hC)

/-- Hölder's inequality on the translated cap with exponents p and p/(p-1). -/
theorem cross_holder (hθ : Angle θ) (hkn : k ≤ n) (hp : 1 < p)
    (h : PrescribedCap θ k p Φ Γ K ν) (h' : PrescribedCap θ k p Φ Λ P N) :
    crossIntegral θ p Φ (capSupport θ Λ N) (capSupport θ Γ ν) ≤
      powerIntegral θ p Φ (capSupport θ Λ N) ^ (1/p) *
      powerIntegral θ p Φ (capSupport θ Γ ν) ^ ((p-1)/p) := by
  let f := fun q => capSupport θ Λ N q * Φ q ^ (1/p)
  let g := fun q => capSupport θ Γ ν q ^ (p-1) * Φ q ^ ((p-1)/p)
  have hc {q} (hq : q ∈ unitCap n θ) := h.datum_positive hθ hkn hq
  have ht (a : ℝ) : ContinuousOn (fun q => Φ q ^ a) (unitCap n θ) :=
    (h.cont hθ).rpow_const fun _ hq => Or.inl (hc hq).ne'
  have hf : ContinuousOn f (unitCap n θ) :=
    (support_smooth h'.surface hθ).continuousOn.mul (ht _)
  have hg : ContinuousOn g (unitCap n θ) := (h.pow_cont hθ _).mul (ht _)
  have ha := ae_restrict_mem (μ:=(μHE[n] : Measure (E (n+1))))
    (unitCap_compact n hθ).measurableSet
  have hi := integral_mul_le_Lp_mul_Lq_of_nonneg (f:=f) (g:=g) (Real.HolderConjugate.conjExponent hp)
    (ha.mono fun q hq => (mul_pos (h'.positive q hq) (Real.rpow_pos_of_pos (hc hq) _)).le)
    (ha.mono fun q hq => (mul_pos (Real.rpow_pos_of_pos (h.positive q hq) _)
      (Real.rpow_pos_of_pos (hc hq) _)).le)
    (cap_memLp hθ hf _) (cap_memLp hθ hg _)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hp₁ : 0 < p-1 := sub_pos.mpr hp
  have he : crossIntegral θ p Φ (capSupport θ Λ N) (capSupport θ Γ ν) =
      capIntegral θ (fun q => f q * g q) := by
    refine integral_congr hθ (fun q hq => ?_)
    dsimp [f,g]
    rw [mul_mul_mul_comm (capSupport θ Λ N q),← Real.rpow_add (hc hq),
      show 1/p + (p-1)/p = 1 by field_simp; ring,Real.rpow_one]
  have h₁ : capIntegral θ (fun q => f q ^ p) = powerIntegral θ p Φ (capSupport θ Λ N) := by
    refine integral_congr hθ (fun q hq => ?_)
    dsimp [f]
    rw [Real.mul_rpow (h'.positive q hq).le (Real.rpow_pos_of_pos (hc hq) _).le,
      ← Real.rpow_mul (hc hq).le,div_mul_cancel₀ _ hp₀.ne',Real.rpow_one]
  have h₂ : capIntegral θ (fun q => g q ^ p.conjExponent) =
      powerIntegral θ p Φ (capSupport θ Γ ν) := by
    refine integral_congr hθ (fun q hq => ?_)
    dsimp [g,Real.conjExponent]
    rw [Real.mul_rpow (Real.rpow_pos_of_pos (h.positive q hq) _).le
        (Real.rpow_pos_of_pos (hc hq) _).le,
      ← Real.rpow_mul (h.positive q hq).le,← Real.rpow_mul (hc hq).le,
      show (p-1)*(p/(p-1)) = p by field_simp,
      show (p-1)/p*(p/(p-1)) = 1 by field_simp,Real.rpow_one]
  rw [he,← h₁,← h₂,show (p-1)/p = 1/p.conjExponent by unfold Real.conjExponent; field_simp]
  exact hi

theorem key_inequalities (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 1 < p)
    (h : PrescribedCap θ k p Φ Γ K ν) (h' : PrescribedCap θ k p Φ Λ P N) :
    let X := powerIntegral θ p Φ (capSupport θ Γ ν)
    let Y := powerIntegral θ p Φ (capSupport θ Λ N)
    let A := crossIntegral θ p Φ (capSupport θ Λ N) (capSupport θ Γ ν)
    0 < X ∧ 0 < Y ∧ 0 < A ∧
    X^((k:ℝ)/(k+1)) * Y^(1/((k:ℝ)+1)) ≤ A ∧ A ≤ Y^(1/p) * X^((p-1)/p) := by
  have hn : 0 < n := by omega
  obtain ⟨u,hu,_,_,huK,_,hs⟩ := h.chart hn hθ hkn
  obtain ⟨v,hv,_,_,hvP,_,ht⟩ := h'.chart hn hθ hkn
  have h₁ : Solves (Real.tan θ) k p (pull θ Φ) u := by
    simpa only [lift_support] using hs.solves hn hθ hkn
  have h₂ : Solves (Real.tan θ) k p (pull θ Φ) v := by
    simpa only [lift_support] using ht.solves hn hθ hkn
  obtain ⟨hx,hy,ha,hl⟩ := pairing_lower_bound hn hθ.tan_pos hkn h₁ h₂
    (cross_pairing_capillary hn hθ hkn h h' hu hv h₂.pos huK hvP)
    ((cross_self (of_acute hθ) h.positive).symm.trans
      (cross_pairing_capillary hn hθ hkn h h hu hu h₁.pos huK huK))
    ((cross_self (of_acute hθ) h'.positive).symm.trans
      (cross_pairing_capillary hn hθ hkn h' h' hv hv h₂.pos hvP hvP))
  exact ⟨hx,hy,ha,hl,cross_holder (of_acute hθ) hkn hp h h'⟩


end Wide

end CapillaryLp

