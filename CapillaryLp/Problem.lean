import CapillaryLp.Round
import CapillaryLp.Surface

/-! # The capillary Lp Christoffel–Minkowski problem

Both the datum and the spherical support are written in the global chart
of the translated spherical cap. The hypersurface is a subset of the
Euclidean half-space, parametrized by its outward unit normal.
-/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {k : ℕ} {p θ : ℝ} {φ : E n → ℝ} {S T : Set (Space n)} {X : E n → Space n}

def Acute (θ : ℝ) : Prop := 0 < θ ∧ θ < Real.pi / 2

theorem Acute.tan_pos (hθ : Acute θ) : 0 < Real.tan θ :=
  Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 hθ.2

theorem Acute.cos_pos (hθ : Acute θ) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,hθ.1],hθ.2⟩

def transform (k : ℕ) (p : ℝ) (φ : E n → ℝ) (x : E n) :=
  φ x ^ (-(1 / (p + k - 1)))

/-- The assumptions on the prescribed function in Theorem 1.1. -/
structure Admissible (θ : ℝ) (k : ℕ) (p : ℝ) (φ : E n → ℝ) : Prop where
  smooth : Smooth (Real.tan θ) φ
  pos : Positive (Real.tan θ) φ
  even : EvenOn (Real.tan θ) φ
  convex : ∀ x ∈ disk n (Real.tan θ), ∀ a, 0 ≤ tau (transform k p φ) x a a
  conormal : ∀ x, ‖x‖ = Real.tan θ →
    fderiv ℝ (transform k p φ) x (mu (Real.tan θ) x) ≤ Real.cot θ * transform k p φ x

def sphericalSupport (X : E n → Space n) := support (affineSupport X)

theorem sphericalSupport_eq (X : E n → Space n) (x : E n) :
    sphericalSupport X x = dot (X x) (normal x) := (dot_normal _ _).symm

theorem Gauss.support_cd2 (hX : Gauss R X) (hx : x ∈ disk n R) :
    ContDiffAt ℝ 2 (sphericalSupport X) x := CapillaryLp.support_cd2 (hX.affine_smooth.reg x hx)

/-- The equation in terms of the eigenvalues of the spherical tensor. -/
structure GeometricSolution (θ : ℝ) (k : ℕ) (p : ℝ) (φ : E n → ℝ)
    (X : E n → Space n) : Prop where
  gauss : Gauss (Real.tan θ) X
  even : ∀ x ∈ disk n (Real.tan θ), X (-x) = reflection (X x)
  equation : ∀ (x : E n) (hx : x ∈ disk n (Real.tan θ)),
    Matrix.eigenEsymm (raised (gMat x) (tauMat (sphericalSupport X) x))
      (raised_symm _ (tauMat_symm (gauss.support_cd2 hx))) k =
        sphericalSupport X x ^ (p-1) * φ x
  robin : ∀ x, ‖x‖ = Real.tan θ →
    fderiv ℝ (sphericalSupport X) x (mu (Real.tan θ) x) = Real.cot θ * sphericalSupport X x

def Realizes (θ : ℝ) (k : ℕ) (p : ℝ) (φ : E n → ℝ) (S : Set (Space n)) : Prop :=
  ∃ X, GeometricSolution θ k p φ X ∧ S = X '' disk n (Real.tan θ)

theorem GeometricSolution.solves (h : GeometricSolution θ k p φ X) (hn : 0 < n)
    (hθ : Acute θ) (hk : k ≤ n) : Solves (Real.tan θ) k p φ (affineSupport X) := by
  have hc := h.gauss.cap hθ.tan_pos
  refine ⟨hc,fun _ hx => hc.support_pos hn hθ.tan_pos (affine_even h.even) hx,fun x hx => ?_⟩
  rw [← sigma_eigen (hc.reg _ hx) hk]
  exact h.equation x hx

@[simp] theorem affineSupport_point (u : E n → ℝ) : affineSupport (point u) = u :=
  funext (plane_point_self u)

theorem Solves.geometric (h : Solves (Real.tan θ) k p φ u) (hθ : Acute θ) (hk : k ≤ n)
    (hs : Smooth (Real.tan θ) u) (he : EvenOn (Real.tan θ) u) :
    GeometricSolution θ k p φ (point u) where
  gauss := h.cap.gauss hs
  even := fun _ hx => even_point hθ.tan_pos h.cap.reg he hx
  equation := by
    intro x hx
    unfold sphericalSupport
    rw [sigma_eigen ((h.cap.gauss hs).affine_smooth.reg _ hx) hk]
    simp only [affineSupport_point]
    exact h.eqn x hx
  robin := by
    intro x hx
    rw [sphericalSupport,affineSupport_point]
    exact robin_angle hθ.1 hθ.2 h.cap hx

theorem Solves.realizes (h : Solves (Real.tan θ) k p φ u) (hθ : Acute θ) (hk : k ≤ n)
    (hs : Smooth (Real.tan θ) u) (he : EvenOn (Real.tan θ) u) :
    Realizes θ k p φ (surface (Real.tan θ) u) := ⟨_,h.geometric hθ hk hs he,rfl⟩

/-- Uniqueness in Theorem 1.1. No structural inequality for φ is needed here. -/
theorem Realizes.unique (hS : Realizes θ k p φ S) (hT : Realizes θ k p φ T)
    (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 1 < p) (hpk : p < k+1) (hθ : Acute θ) :
    S = T := by
  have hn : 0 < n := by omega
  obtain ⟨X,hX,rfl⟩ := hS
  obtain ⟨Y,hY,rfl⟩ := hT
  rw [← hX.gauss.image,← hY.gauss.image]
  exact ((hX.solves hn hθ hkn).unique_surface (hY.solves hn hθ hkn) hn hθ.tan_pos hkn hp hpk).1

theorem existsUnique_of_solves (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 1 < p)
    (hpk : p < k+1) (hθ : Acute θ) (h : Solves (Real.tan θ) k p φ u)
    (hs : Smooth (Real.tan θ) u) (he : EvenOn (Real.tan θ) u) :
    ∃! S, Realizes θ k p φ S := by
  have hS := h.realizes hθ hkn hs he
  exact ⟨_,hS,fun _ hT => hT.unique hS hk hkn hp hpk hθ⟩

theorem round_problem (hk : 1 ≤ k) (hkn : k ≤ n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) : ∃! S, Realizes θ k p (roundData (n := n) (Real.tan θ) k p) S :=
  existsUnique_of_solves hk hkn hp hpk hθ (model_solves n k p hθ.tan_pos)
    (fun _ _ => (model_smooth _).contDiffAt) (model_even n _)


end CapillaryLp

