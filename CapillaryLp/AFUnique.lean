import CapillaryLp.AFEven
import CapillaryLp.IntegralUnique

/-! # Uniqueness by the equality case of the Alexandrov–Fenchel inequality -/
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

theorem solution_scale_one (hR : 0 < R) (hkn : k ≤ n) (hp : p < k+1)
    (hu : Solves R k p φ u) (hv : Solves R k p φ v)
    (hc : 0 < c) (he : EqOn v (c • u) (disk n R)) : c = 1 := by
  have hx := zero_mem_disk n hR.le
  have ht : 0 < sigma k u 0 := div_pos (mul_pos (by exact_mod_cast Nat.choose_pos hkn)
    (area_pos hu.cap k hx)) (Hess_w_pos _).det_pos
  have he' : sigma k v 0 = c^k * sigma k u 0 := by
    rw [← sigma_smul hu.cap.reg hx hkn]
    unfold sigma area mixedHess
    rw [disk_Hess_eq hR hv.cap.reg (hu.cap.smul hc).reg he hx]
  have hs : support v 0 = c * support u 0 := by
    rw [support,support,he hx,Pi.smul_apply,smul_eq_mul,mul_div_assoc]
  have hh : c ^ (p-1) = c ^ (k:ℝ) := by
    rw [Real.rpow_natCast]
    apply mul_right_cancel₀ ht.ne'
    rw [← he',hv.eqn _ hx,hu.eqn _ hx,hs,Real.mul_rpow hc.le (support_pos hu.pos _ hx).le,
      mul_assoc]
  rcases lt_trichotomy c 1 with h|h|h
  · exact False.elim ((Real.rpow_lt_rpow_of_exponent_gt hc h (show p-1 < k by linarith)).ne hh.symm)
  · exact h
  exact False.elim ((Real.rpow_lt_rpow_of_exponent_lt h (show p-1 < k by linarith)).ne hh)

theorem power_scale (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n)
    (hu : Solves R k p φ u) (hv : Solves R k p φ v) (hR : 0 < R)
    (heu : EvenOn R u) (hev : EvenOn R v)
    (h : A = (n.choose k:ℝ) * pairing R k v u)
    (hx : X = (n.choose k:ℝ) * pairing R k u u)
    (hy : Y = (n.choose k:ℝ) * pairing R k v v) (he : X = Y) (ha : X = A) :
    ∃ c : ℝ, 0 < c ∧ EqOn v (c • u) (disk n R) := by
  have hc : (n.choose k:ℝ) ≠ 0 := (show 0 < (n.choose k:ℝ) by exact_mod_cast Nat.choose_pos hkn).ne'
  have hu' := mul_left_cancel₀ hc (hx.symm.trans (he.trans hy))
  have hv' := mul_left_cancel₀ hc (hx.symm.trans (ha.trans h))
  exact pairing_af_even hn hR hu.cap hv.cap heu hev hk hkn (by rw [← hu',← hv',pow_succ])

theorem prescribed_unique_af (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : 1 < p) (hpk : p < k+1) (h : PrescribedCap θ k p Φ Γ K ν)
    (h' : PrescribedCap θ k p Φ Λ P N) (hg : EvenSurface Γ) (hl : EvenSurface Λ) :
    EqOn (capSupport θ Γ ν) (capSupport θ Λ N) (unitCap n θ) ∧
      Γ = Λ ∧ K = P ∧ EqOn ν N Γ := by
  have hn : 0 < n := by omega
  obtain ⟨u,hu,_,_,huK,ha,hs⟩ := h.chart hn hθ hkn.le
  obtain ⟨v,hv,_,_,hvP,hb,ht⟩ := h'.chart hn hθ hkn.le
  have h₁ : Solves (Real.tan θ) k p (pull θ Φ) u := by
    simpa only [lift_support] using hs.solves hn hθ hkn.le
  have h₂ : Solves (Real.tan θ) k p (pull θ Φ) v := by
    simpa only [lift_support] using ht.solves hn hθ hkn.le
  have heu : EvenOn (Real.tan θ) u := by simpa only [lift_support] using hs.even hg
  have hev : EvenOn (Real.tan θ) v := by simpa only [lift_support] using ht.even hl
  obtain ⟨he,hc⟩ := power_equal hθ hk hkn.le hp hpk h h'
  obtain ⟨c,hc',hu'⟩ := power_scale (by omega) hk hkn.le h₁ h₂ hθ.tan_pos heu hev
    (cross_pairing_capillary hn hθ hkn.le h h' hu hv h₂.pos huK hvP)
    ((cross_self (of_acute hθ) h.positive).symm.trans
      (cross_pairing_capillary hn hθ hkn.le h h hu hu h₁.pos huK huK))
    ((cross_self (of_acute hθ) h'.positive).symm.trans
      (cross_pairing_capillary hn hθ hkn.le h' h' hv hv h₂.pos hvP hvP))
    he hc
  have hs' : EqOn (capSupport θ Λ N) (c • capSupport θ Γ ν) (unitCap n θ) := by
    intro q hq
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    change pull θ (capSupport θ Λ N) x = c * pull θ (capSupport θ Γ ν) x
    rw [← hb.value hx,← ha.value hx,support,support,hu' hx,Pi.smul_apply,smul_eq_mul,mul_div_assoc]
  rw [solution_scale_one hθ.tan_pos hkn.le hpk h₁ h₂ hc' hu',one_smul] at hs'
  exact ⟨hs'.symm,support_determines h.surface h'.surface (of_acute hθ) hn hs'.symm⟩

/-- The support of an even solution is positive on the whole cap. -/
theorem OnCap.prescribed (h : OnCap θ k p Φ Γ) (hθ : Acute θ) (hn : 0 < n) (hk : k ≤ n) :
    ∃ K ν, PrescribedCap θ k p Φ Γ K ν := by
  obtain ⟨he,K,ν,hΓ,hf⟩ := h
  obtain ⟨u,hu,_,hg,_,ha⟩ := affine_of_surface hΓ hn hθ
  have heu := (hu.even_iff hθ.tan_pos).mp (hg ▸ he)
  have hpos : Positive (Real.tan θ) u := fun _ hx => hu.support_pos hn hθ.tan_pos heu hx
  refine ⟨K,ν,(prescribed_iff hΓ hn hθ hk ?_).mpr hf⟩
  intro q hq
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  exact (support_pos hpos x hx).trans_eq (ha.value hx)

/-- Uniqueness in §6, including the equality case of Alexandrov–Fenchel. -/
theorem OnCap.unique_af (h : OnCap θ k p Φ Γ) (h' : OnCap θ k p Φ Λ)
    (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1) :
    Γ = Λ := by
  obtain ⟨_,_,hu⟩ := h.prescribed hθ (by omega) hkn.le
  obtain ⟨_,_,hv⟩ := h'.prescribed hθ (by omega) hkn.le
  exact (prescribed_unique_af hθ hk hkn hp hpk hu hv h.1 h'.1).2.1

end Wide

theorem SurfaceSolution.unique_af {Λ : Set (E (n+1))} (h : SurfaceSolution θ k p φ Λ)
    (h' : SurfaceSolution θ k p φ Γ) (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hp : 1 < p) (hpk : p < k+1) : Λ = Γ := by
  let Φ := φ ∘ coordinates (Real.tan θ)
  have he : EqOn φ (Wide.pull θ Φ) (disk n (Real.tan θ)) := by
    intro x _
    simp only [Φ,Wide.pull,Function.comp_apply,coordinates_zeta]
  exact ((Wide.onCap_iff hθ he).mpr h).unique_af ((Wide.onCap_iff hθ he).mpr h')
    hθ hk hkn hp hpk

end CapillaryLp

