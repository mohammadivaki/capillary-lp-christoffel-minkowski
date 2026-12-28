import CapillaryLp.PathClosed
import CapillaryLp.AdmissiblePath

/-! # The capillary Lp Christoffel–Minkowski theorem -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}
variable {k : ℕ} {a b t p q θ : ℝ} {φ f g : E n → ℝ}

theorem Solves.replace (hu : Solves R k p f u) (he : EqOn f φ (disk n R)) :
    Solves R k p φ u :=
  ⟨hu.cap,hu.pos,fun _ hx => by rw [← he hx]; exact hu.eqn _ hx⟩

theorem existence (hR : 0 < R) (hk : 1 ≤ k) (hkn : k < n) (hp : 1 ≤ p) (hpk : p < k+1)
    (hd : Smooth R φ) (hφ : Positive R φ) (he : EvenOn R φ)
    (hc : ConvexDatum R (lift (transform k p φ))) :
    ∃ u, ContDiff ℝ ∞ u ∧ EvenOn R u ∧ Solves R k p φ u := by
  obtain ⟨f,hf,hf',he',hc',heq⟩ := smooth_transformed hR hd hφ he hc
  have hh := interpolate_continuation hR hk hkn.le hp hf hf' he' hc'
  obtain ⟨u,hu,hu',hs⟩ := hh.all hR hk hkn hpk (right_mem_Icc.mpr zero_le_one)
  rw [show exponent p 1 = p by unfold exponent; ring] at hs
  exact ⟨u,hu,hu',hs.replace (interpolate_end hk hp hφ heq)⟩

/-- Theorem 1.1 of arXiv:2512.15464v3. The spherical cap is parametrized by
the closed ball of radius tan θ. The set S is the image of its inverse Gauss map. -/
theorem theorem_1_1 (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) : ∃! S, Realizes θ k p φ S := by
  obtain ⟨u,hu,he,hs⟩ := existence hθ.tan_pos hk hkn hp.le hpk hφ.smooth hφ.pos hφ.even
    (hφ.datum hθ)
  exact existsUnique_of_solves hk hkn.le hp hpk hθ hs (fun _ _ => hu.contDiffAt) he

end CapillaryLp

