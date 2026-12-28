import CapillaryLp.PrescribedCap

/-! # The quotient of the support by the model support on the cap -/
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


def normalized (θ : ℝ) (σ : E (n+1) → ℝ) (q : E (n+1)) := σ q / weight θ q

def capRatioMat (θ : ℝ) (g : E (n+1) → ℝ) (q : E (n+1)) : Mat n :=
  let R := Real.tan θ
  let x := coordinates R q
  let f := pull θ g
  let D := fderivWithin ℝ f (disk n R)
  let H := fderivWithin ℝ D (disk n R)
  Matrix.of fun i j =>
    weight θ q * (H x (e i) (e j) - D x (connection x (e i) (e j))) +
    D x (e i) * fderiv ℝ (ell R) x (e j) + D x (e j) * fderiv ℝ (ell R) x (e i) +
    g q * metric x (e i) (e j)

theorem normalized_eq (hθ : Acute θ)
    (he : EqOn (support u) (pull θ σ) (disk n (Real.tan θ))) :
    EqOn (ratio (Real.tan θ) u) (pull θ (normalized θ σ)) (disk n (Real.tan θ)) := by
  intro x hx
  rw [ratio,he hx,← weight_pull hθ]
  rfl

theorem capRatioMat_eq (hθ : Acute θ) (hu : Cap (Real.tan θ) u)
    (he : EqOn (support u) (pull θ σ) (disk n (Real.tan θ)))
    (hx : x ∈ disk n (Real.tan θ)) :
    capRatioMat θ (normalized θ σ) (zeta (Real.tan θ) x) =
      ratioMat (Real.tan θ) (ratio (Real.tan θ) u) x := by
  have hh := normalized_eq hθ he
  have hc : C2 (Real.tan θ) (ratio (Real.tan θ) u) :=
    fun _ hy => ratio_cd2 hθ.tan_pos (hu.reg _ hy)
  have hd : EqOn (fderiv ℝ (ratio (Real.tan θ) u))
      (fderivWithin ℝ (pull θ (normalized θ σ)) (disk n (Real.tan θ))) (disk n (Real.tan θ)) :=
    fun _ hy => (disk_fderivWithin_eq hθ.tan_pos hy (hc.diff hy) hh).symm
  have hw : weight θ (zeta (Real.tan θ) x) = ell (Real.tan θ) x := weight_pull hθ _
  have hg : normalized θ σ (zeta (Real.tan θ) x) = ratio (Real.tan θ) u x := (hh hx).symm
  ext i j
  simp only [capRatioMat,coordinates_zeta,Matrix.of_apply,disk_fderivWithin_eq hθ.tan_pos hx
    (hc.diffD hx) hd,← hd hx,hw,hg,ratioMat,ratioTensor,covHess,D2]

theorem proposition_3_2 (h : PrescribedCap θ k Q Φ Γ K ν) (hn : 0 < n)
    (hθ : Acute θ) (hk : k ≤ n) :
    let g := normalized θ (capSupport θ Γ ν)
    (∀ q ∈ unitCap n θ, ∃ hs : (capRatioMat θ g q).IsHermitian,
      Matrix.eigenEsymm (raised (capMetric θ q) (capRatioMat θ g q)) (raised_symm _ hs) k =
        (g q * weight θ q) ^ (Q-1) * Φ q) ∧
    ∀ q ∈ unitCap n θ ∩ ground n, capConormal θ g q = 0 := by
  obtain ⟨u,hu,_,he,_⟩ := h.solves hn hθ hk
  obtain ⟨hh,hb⟩ := CapillaryLp.proposition_3_2 hu hθ.tan_pos hk
  have hg := normalized_eq hθ he
  constructor
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    have hs := hh x hx
    rw [hg hx,← weight_pull hθ] at hs
    rw [capRatioMat_eq hθ hu.cap he hx,capMetric,coordinates_zeta]
    exact hs
  · rintro q ⟨hq,hb'⟩
    obtain ⟨x,hx,rfl⟩ := (zeta_bijective n hθ).surjOn hq
    rw [capConormal_zeta hθ hx (cd2_diff (ratio_cd2 hθ.tan_pos (hu.cap.reg _ hx))) hg]
    exact hb x ((zeta_ground hθ).mp hb')


end Wide

end CapillaryLp

