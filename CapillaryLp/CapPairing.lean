import CapillaryLp.AreaOnCap
import CapillaryLp.PrescribedCap

/-! # Integration of the curvature polynomial on the translated cap -/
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

def capIntegral (θ : ℝ) (Φ : E (n+1) → ℝ) :=
  ∫ q in unitCap n θ, Φ q ∂μHE[n]

theorem capIntegral_chart (hθ : Acute θ) (Φ : E (n+1) → ℝ) :
    capIntegral θ Φ = ∫ x in disk n (Real.tan θ), sphericalDensity x * pull θ Φ x := by
  rw [capIntegral,unitCap_acute n hθ,← push_spherical,push,(zeta_meas n _).integral_map,
    integral_withDensity_eq_integral_toReal_smul₀
      ((sphericalDensity_cont n _).aemeasurable measurableSet_closedBall).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_closedBall fun x _ => ?_
  rw [ENNReal.toReal_ofReal (sphericalDensity_pos _).le,smul_eq_mul]
  rfl

theorem integral_congr (hθ : Angle θ) (he : EqOn Φ Ψ (unitCap n θ)) :
    capIntegral θ Φ = capIntegral θ Ψ :=
  setIntegral_congr_fun (unitCap_compact n hθ).measurableSet he

theorem integral_mono (hθ : Angle θ) (hf : ContinuousOn Φ (unitCap n θ))
    (hg : ContinuousOn Ψ (unitCap n θ)) (he : ∀ q ∈ unitCap n θ, Φ q ≤ Ψ q) :
    capIntegral θ Φ ≤ capIntegral θ Ψ :=
  setIntegral_mono_on (integrable_on_cap hθ hf) (integrable_on_cap hθ hg)
    (unitCap_compact n hθ).measurableSet he

theorem integral_pairing (hθ : Acute θ) (hk : k ≤ n) (hu : AffineSupport θ σ u)
    (hr : C2 (Real.tan θ) u) (hv : EqOn (support v) (pull θ τ) (disk n (Real.tan θ))) :
    capIntegral θ (fun q => τ q * roundSigma θ k σ q) =
      (n.choose k:ℝ) * pairing (Real.tan θ) k v u := by
  rw [capIntegral_chart hθ,pairing,← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_closedBall fun x hx => ?_
  change sphericalDensity x * (pull θ τ x * roundSigma θ k σ (zeta (Real.tan θ) x)) = _
  rw [hu.sigma_eq hθ hx (hr _ hx) hk,← hv hx,sigma,support,sphericalDensity]
  have hw := w_pos x
  have hd := (Hess_w_pos x).det_pos
  field_simp

theorem weight_le_one (hθ : Acute θ) (hq : q ∈ unitCap n θ) : weight θ q ≤ 1 := by
  obtain ⟨x,_,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  change pull θ (weight θ) x ≤ _
  rw [weight_pull hθ,ell,support,model,div_le_iff₀ (w_pos x),one_mul]
  exact sub_le_self _ (by positivity)

theorem PrescribedCap.sigma_value (h : PrescribedCap θ k Q Φ Γ K ν)
    (hq : q ∈ unitCap n θ) :
    roundSigma θ k (capSupport θ Γ ν) q = capSupport θ Γ ν q ^ (Q-1) * Φ q := by
  nth_rw 1 [← h.equation q hq]
  rw [← mul_assoc,← Real.rpow_add (h.positive _ hq),
    show Q-1+(1-Q) = 0 by ring,Real.rpow_zero,one_mul]

theorem PrescribedCap.cont (h : PrescribedCap θ k Q Φ Γ K ν) (hθ : Angle θ) :
    ContinuousOn Φ (unitCap n θ) := by
  have hs : IsCapSupport θ (capSupport θ Γ ν) := ⟨Γ,K,ν,h.surface,fun _ _ => rfl⟩
  have hc := (support_smooth h.surface hθ).continuousOn
  exact ((hc.rpow_const (p:=1-Q) (fun q hq => Or.inl (h.positive _ hq).ne')).mul
    (hs.roundSigma_cont hθ k)).congr (fun _ hq => (h.equation _ hq).symm)

theorem integration_by_parts (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k ≤ n)
    (h : PrescribedCap θ k Q Φ Γ K ν) :
    capIntegral θ (fun q => capSupport θ Γ ν q * roundSigma θ (k-1) (capSupport θ Γ ν) q) =
      ((n.choose (k-1):ℝ) / n.choose k) *
        capIntegral θ (fun q => weight θ q * roundSigma θ k (capSupport θ Γ ν) q) := by
  have hn : 0 < n := by omega
  obtain ⟨u,hu,_,_,_,ha,_⟩ := h.chart hn hθ hkn
  have hv : EqOn (support (model (Real.tan θ))) (pull θ (weight θ))
      (disk n (Real.tan θ)) := fun x _ => (weight_pull hθ x).symm
  have hp : Positive (Real.tan θ) u := by
    intro x hx
    have hh := h.positive _ ((zeta_bijective n hθ).mapsTo hx)
    have hs : 0 < support u x := hh.trans_eq (ha.value hx).symm
    rw [support,lt_div_iff₀ (w_pos x),zero_mul] at hs
    exact hs
  have hc : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn
  have ht := pairing_model hn hθ.tan_pos hu hp (show k-1 < n by omega)
  rw [Nat.sub_add_cancel hk] at ht
  rw [integral_pairing hθ (by omega : k-1 ≤ n) ha hu.reg ha.value,
    integral_pairing hθ hkn ha hu.reg hv,ht]
  field_simp


end Wide

end CapillaryLp

