import CapillaryLp.SurfaceParallel
import CapillaryLp.SurfaceSolution

/-! # The affine coordinates on the translated spherical cap -/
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


def pull (θ : ℝ) (Φ : E (n+1) → ℝ) := Φ ∘ zeta (Real.tan θ)

theorem zeta_bijective (n : ℕ) (hθ : Acute θ) :
    BijOn (zeta (Real.tan θ)) (disk n (Real.tan θ)) (unitCap n θ) := by
  rw [unitCap_acute n hθ]
  exact ⟨fun _ hx => mem_image_of_mem _ hx,(zeta_meas n _).injective.injOn,Subset.rfl⟩

theorem zeta_ground (hθ : Acute θ) :
    zeta (Real.tan θ) x ∈ ground n ↔ ‖x‖ = Real.tan θ := by
  change ⟪direction x - ambient n (pole n (Real.tan θ)),vertical n⟫ = 0 ↔ _
  rw [inner_sub_left,sub_eq_zero,direction_vertical,vertical_component]
  change (w x)⁻¹ = (Real.sqrt (1 + Real.tan θ^2))⁻¹ ↔ _
  rw [inv_inj,← sq_eq_sq₀ (w_pos x).le (Real.sqrt_nonneg _),w_sq,Real.sq_sqrt (by positivity),
    add_right_inj,sq_eq_sq₀ (norm_nonneg _) hθ.tan_pos.le]

theorem zeta_rhs (hθ : Acute θ) (x : E n) :
    translate θ (zeta (Real.tan θ) x) = direction x := by
  rw [translate,← pole_angle n hθ]
  exact shiftUp_zeta _ _

theorem zeta_reflect (R : ℝ) (x : E n) : horizontalReflection (zeta R x) = zeta R (-x) := by
  rw [zeta_chart,zeta_chart,reflection_ambient]
  simp [reflection,chart,normal,pole]

theorem zeta_smooth (n : ℕ) (R : ℝ) : ContDiff ℝ ∞ (zeta (n:=n) R) :=
  (direction_smooth n).sub contDiff_const

theorem pull_smooth (hθ : Acute θ) (hΦ : ContDiffOn ℝ ∞ Φ (unitCap n θ)) :
    ContDiffOn ℝ ∞ (pull θ Φ) (disk n (Real.tan θ)) :=
  hΦ.comp (zeta_smooth n _).contDiffOn (zeta_bijective n hθ).mapsTo

theorem support_pull (h : CapillarySurface θ Γ K ν) (hθ : Acute θ) :
    Supports (Real.tan θ) Γ (pull θ (capSupport θ Γ ν)) := by
  intro x hx
  have hh := (support_max h (of_acute hθ) ((zeta_bijective n hθ).mapsTo hx)).1
  rw [zeta_rhs hθ] at hh
  exact hh

theorem weight_pull (hθ : Acute θ) (x : E n) :
    pull θ (weight θ) x = ell (Real.tan θ) x := by
  rw [pull,Function.comp_apply,weight,← capWeight_angle hθ,capWeight_zeta]

theorem extend_pull (hθ : Acute θ) (hΦ : ContDiffOn ℝ ∞ Φ (unitCap n θ)) :
    ∃ φ : E n → ℝ, Smooth (Real.tan θ) φ ∧ EqOn φ (pull θ Φ) (disk n (Real.tan θ)) := by
  obtain ⟨φ,hφ,he⟩ := extend_disk (m:=⊤) hθ.tan_pos (pull_smooth hθ hΦ)
  exact ⟨φ,fun _ _ => hφ.contDiffAt,he⟩

theorem region_coordinates (hθ : Acute θ) (hq : q ∈ unitCap n θ) :
    coordinates (Real.tan θ) q ∈ disk n (Real.tan θ) ∧
    zeta (Real.tan θ) (coordinates (Real.tan θ) q) = q := by
  obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
  rw [coordinates_zeta]
  exact ⟨hx,rfl⟩

theorem disk_fderivWithin_eq {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {D G : E n → B}
    (hR : 0 < R) (hx : x ∈ disk n R)
    (hG : DifferentiableAt ℝ G x) (h : EqOn G D (disk n R)) :
    fderivWithin ℝ D (disk n R) x = fderiv ℝ G x :=
  (hG.hasFDerivAt.hasFDerivWithinAt.congr h.symm (h hx).symm).fderivWithin (disk_unique n hR _ hx)

def tauWithin (R : ℝ) (u : E n → ℝ) (x a b : E n) :=
  fderivWithin ℝ (fderivWithin ℝ u (disk n R)) (disk n R) x a b -
    fderivWithin ℝ u (disk n R) x (connection x a b) + u x * metric x a b

theorem tauWithin_eq (hR : 0 < R) (hx : x ∈ disk n R) (hu : C2 R u)
    (h : EqOn u v (disk n R)) (a b : E n) : tauWithin R v x a b = tau u x a b := by
  have hh : EqOn (fderiv ℝ u) (fderivWithin ℝ v (disk n R)) (disk n R) :=
    fun _ hy => (disk_fderivWithin_eq hR hy (hu.diff hy) h).symm
  rw [tauWithin,disk_fderivWithin_eq hR hx (hu.diffD hx) hh,← hh hx,← h hx]
  rfl


end Wide

end CapillaryLp

