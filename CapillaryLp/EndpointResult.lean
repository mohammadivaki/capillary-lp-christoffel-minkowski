import CapillaryLp.EndpointUnique
import CapillaryLp.PowerFamily
import CapillaryLp.SurfaceSolution

/-! # The unique even solution along the prescribed family of Section 6 -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {k : ℕ} {a b p q θ : ℝ} {φ : E n → ℝ}

variable {Γ Λ : Set (E (n+1))}

theorem SurfaceSolution.unique_even (h : SurfaceSolution θ k q φ Γ)
    (h' : SurfaceSolution θ k q φ Λ) (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hq : 1 ≤ q) (hqk : q < k+1) : Γ = Λ := by
  obtain ⟨u,hu,hu',rfl⟩ := h.solves (by omega) hθ hkn.le
  obtain ⟨v,hv,hv',rfl⟩ := h'.solves (by omega) hθ hkn.le
  have he := hu.unique_even hv hθ.tan_pos hk hkn hq hqk hu' hv'
  rw [sheet_image,sheet_image,disk_surface_eq hθ.tan_pos hu.cap.reg hv.cap.reg he]

theorem Solves.surface_solution (h : Solves (Real.tan θ) k q φ u) (hθ : Acute θ)
    (hn : 0 < n) (hkn : k ≤ n) (hs : Smooth (Real.tan θ) u) (he : EvenOn (Real.tan θ) u) :
    SurfaceSolution θ k q φ (sheet (Real.tan θ) u) :=
  ((graph_iff_realizes hn hθ).mpr ⟨_,h.realizes hθ hkn hs he,sheet_image _ _⟩).surface hn hθ

theorem admissible_surface (hk : 1 ≤ k) (hkn : k < n) (hq : 1 ≤ q) (hqk : q < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k q φ) : ∃! Γ, SurfaceSolution θ k q φ Γ := by
  obtain ⟨u,hs,he,h⟩ := existence hθ.tan_pos hk hkn hq hqk hφ.smooth hφ.pos hφ.even (hφ.datum hθ)
  have hc := h.surface_solution hθ (by omega) hkn.le (fun _ _ => hs.contDiffAt) he
  exact ⟨_,hc,fun _ h' => h'.unique_even hc hθ hk hkn hq hqk⟩

/-- This includes the initial density at q = 1 and the prescribed density at q = p. -/
theorem section_6 (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (hq : q ∈ Icc 1 p) :
    ∃! Γ, SurfaceSolution θ k q (psi k p φ q) Γ :=
  admissible_surface hk hkn hq.1 (hq.2.trans_lt hpk) hθ (hφ.power hk hp.le hq.1)

theorem section_6_start (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) :
    ∃! Γ, SurfaceSolution θ k 1 (fun x => φ x ^ ((k:ℝ) / (p + k - 1))) Γ := by
  rw [← funext (psi_start k p φ)]
  exact section_6 hk hkn hp hpk hθ hφ (left_mem_Icc.mpr hp.le)

end CapillaryLp

