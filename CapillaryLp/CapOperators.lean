import CapillaryLp.CapCoordinates

/-! # The prescribed function and the equation on the cap -/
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


/-- The entries of the metric in the chart x ↦ ζ(x). -/
def capMetric (θ : ℝ) (q : E (n+1)) := gMat (coordinates (Real.tan θ) q)

/-- The two tangent vectors a and b are written in the basis induced by ζ. -/
def capTau (θ : ℝ) (Φ : E (n+1) → ℝ) (q : E (n+1)) :=
  tauWithin (Real.tan θ) (pull θ Φ) (coordinates (Real.tan θ) q)

def capTensor (θ : ℝ) (Φ : E (n+1) → ℝ) (q : E (n+1)) : Mat n :=
  Matrix.of fun i j => capTau θ Φ q (e i) (e j)

def capConormal (θ : ℝ) (Φ : E (n+1) → ℝ) (q : E (n+1)) :=
  let R := Real.tan θ
  let x := coordinates R q
  fderivWithin ℝ (pull θ Φ) (disk n R) x (mu R x)

def capPower (k : ℕ) (p : ℝ) (Φ : E (n+1) → ℝ) (q : E (n+1)) :=
  Φ q ^ (-(1/(p+k-1)))

structure AdmissibleOnCap (θ : ℝ) (k : ℕ) (p : ℝ) (Φ : E (n+1) → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ Φ (unitCap n θ)
  positive : ∀ q ∈ unitCap n θ, 0 < Φ q
  even : ∀ q ∈ unitCap n θ, Φ (horizontalReflection q) = Φ q
  convex : ∀ q ∈ unitCap n θ, ∀ a, 0 ≤ capTau θ (capPower k p Φ) q a a
  conormal : ∀ q ∈ unitCap n θ ∩ ground n,
    capConormal θ (capPower k p Φ) q ≤ Real.cot θ * capPower k p Φ q

structure CapEquation (θ : ℝ) (k : ℕ) (p : ℝ) (Φ σ : E (n+1) → ℝ) : Prop where
  equation : ∀ q ∈ unitCap n θ, ∃ h : (capTensor θ σ q).IsHermitian,
    Matrix.eigenEsymm (raised (capMetric θ q) (capTensor θ σ q)) (raised_symm _ h) k =
      σ q ^ (p-1) * Φ q
  robin : ∀ q ∈ unitCap n θ ∩ ground n, capConormal θ σ q = Real.cot θ * σ q

theorem capTau_zeta (hθ : Acute θ) (hx : x ∈ disk n (Real.tan θ)) (hs : C2 (Real.tan θ) s)
    (he : EqOn s (pull θ σ) (disk n (Real.tan θ))) (a b : E n) :
    capTau θ σ (zeta (Real.tan θ) x) a b = tau s x a b := by
  rw [capTau,coordinates_zeta,tauWithin_eq hθ.tan_pos hx hs he]

theorem capTensor_zeta (hθ : Acute θ) (hx : x ∈ disk n (Real.tan θ)) (hs : C2 (Real.tan θ) s)
    (he : EqOn s (pull θ σ) (disk n (Real.tan θ))) :
    capTensor θ σ (zeta (Real.tan θ) x) = tauMat s x := by
  ext i j
  exact capTau_zeta hθ hx hs he _ _

theorem capConormal_zeta (hθ : Acute θ) (hx : x ∈ disk n (Real.tan θ))
    (hs : DifferentiableAt ℝ s x) (he : EqOn s (pull θ σ) (disk n (Real.tan θ))) :
    capConormal θ σ (zeta (Real.tan θ) x) = fderiv ℝ s x (mu (Real.tan θ) x) := by
  simp only [capConormal,coordinates_zeta,disk_fderivWithin_eq hθ.tan_pos hx hs he]

theorem AdmissibleOnCap.extend (hΦ : AdmissibleOnCap θ k p Φ) (hθ : Acute θ) :
    ∃ φ : E n → ℝ, Admissible θ k p φ ∧ EqOn φ (pull θ Φ) (disk n (Real.tan θ)) := by
  obtain ⟨φ,hφ,he⟩ := extend_pull hθ hΦ.smooth
  have hm := (zeta_bijective n hθ).mapsTo
  have hp : Positive (Real.tan θ) φ := fun x hx => (he hx).symm ▸ hΦ.positive _ (hm hx)
  have hc : C2 (Real.tan θ) (transform k p φ) := fun x hx =>
    cd_transform (hφ.reg _ hx) (hp x hx) _ _
  have ht : EqOn (transform k p φ) (pull θ (capPower k p Φ)) (disk n (Real.tan θ)) := by
    intro x hx
    rw [transform,he hx]
    rfl
  refine ⟨φ,⟨hφ,hp,?_,?_,?_⟩,he⟩
  · intro x hx
    rw [he (by simpa using hx : -x ∈ disk n (Real.tan θ)),he hx]
    simpa only [pull,Function.comp_apply,zeta_reflect] using hΦ.even _ (hm hx)
  · intro x hx a
    rw [← capTau_zeta hθ hx hc ht]
    exact hΦ.convex _ (hm hx) _
  · intro x hx
    have hu := mem_disk.mpr hx.le
    rw [← capConormal_zeta hθ hu (hc.diff hu) ht,ht hu]
    exact hΦ.conormal _ ⟨hm hu,(zeta_ground hθ).mpr hx⟩

theorem cap_equation_iff (hθ : Acute θ) (hs : C2 (Real.tan θ) s)
    (he : EqOn s (pull θ σ) (disk n (Real.tan θ)))
    (hf : EqOn φ (pull θ Φ) (disk n (Real.tan θ))) :
    CapEquation θ k p Φ σ ↔ SphericalEquation θ k p φ s := by
  have hm := zeta_bijective n hθ
  constructor
  · intro h
    refine ⟨hs,fun x hx => ?_,fun x hx => ?_⟩
    · have hq := h.equation _ (hm.mapsTo hx)
      rw [capTensor_zeta hθ hx hs he,capMetric,coordinates_zeta] at hq
      rw [he hx,hf hx]
      exact hq.choose_spec
    · have hu := mem_disk.mpr hx.le
      rw [← capConormal_zeta hθ hu (hs.diff hu) he,he hu]
      exact h.robin _ ⟨hm.mapsTo hu,(zeta_ground hθ).mpr hx⟩
  · intro h
    constructor
    · intro q hq
      obtain ⟨x,hx,rfl⟩ := hm.surjOn hq
      rw [capTensor_zeta hθ hx hs he,capMetric,coordinates_zeta]
      refine ⟨tauMat_symm (hs _ hx),?_⟩
      have hh := h.equation x hx
      rw [he hx,hf hx] at hh
      exact hh
    · rintro q ⟨hq,hg⟩
      obtain ⟨x,hx,rfl⟩ := hm.surjOn hq
      rw [capConormal_zeta hθ hx (hs.diff hx) he,h.robin _ ((zeta_ground hθ).mp hg),he hx]
      rfl


end Wide

end CapillaryLp

