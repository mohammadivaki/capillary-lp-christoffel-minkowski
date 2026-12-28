import CapillaryLp.StereoGauss

/-! # The tangent space and the second fundamental form up to the edge of a patch -/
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

namespace NormalPatch

variable {a₁ b₁ : E n}

theorem orthogonal (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) (a : E n) :
    ⟪fderiv ℝ Y x a,Z x⟫ = 0 ∧ ⟪fderiv ℝ Z x a,Z x⟫ = 0 := by
  obtain ⟨C⟩ := h.charts _ hx
  obtain ⟨B,hB⟩ := h.transition hx C
  rw [← (hB a).1,← (hB a).2,← h.normal _ hx]
  exact ⟨C.tangent _,C.tangentN _⟩

theorem second (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) (ha : a₁ ≠ 0) :
    0 < ⟪fderiv ℝ Y x a₁,fderiv ℝ Z x a₁⟫ := by
  obtain ⟨C⟩ := h.charts _ hx
  obtain ⟨B,hB⟩ := h.transition hx C
  rw [← (hB a₁).1,← (hB a₁).2]
  exact C.second _ (fun h => ha (B.injective (h.trans (map_zero _).symm)))

theorem immersion (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) :
    Function.Injective (fderiv ℝ Y x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra hn
  have hp := h.second hx hn
  rw [ha,inner_zero_left] at hp
  exact lt_irrefl _ hp

theorem weingarten (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) (a b : E n) :
    ⟪fderiv ℝ Y x a,fderiv ℝ Z x b⟫ = -⟪fderiv ℝ (fderiv ℝ Y) x b a,Z x⟫ := by
  let F (z : E n) := ⟪fderiv ℝ Y z a,Z z⟫
  have he : EqOn F (fun _ => 0) (disk n R) := fun _ hz => (h.orthogonal hz a).1
  have hd := (h.smoothY.contDiffAt (x:=x) |>.fderiv_right (m:=1)
    (by simp)).differentiableAt one_ne_zero
  have ha := hd.clm_apply (differentiableAt_const (𝕜:=ℝ) (x:=x) a)
  have hc : DifferentiableAt ℝ F x := ha.inner ℝ (h.diffZ _)
  have hh := DFunLike.congr_fun (disk_deriv_eq h.positive hx hc (differentiableAt_const _) he) b
  unfold F at hh
  rw [fderiv_inner_apply ℝ ha (h.diffZ _),fderiv_clm_apply hd (differentiableAt_const a)] at hh
  simp at hh
  linarith

theorem second_symm (h : NormalPatch R Γ ν Y Z) (hx : x ∈ disk n R) (a b : E n) :
    ⟪fderiv ℝ Y x a,fderiv ℝ Z x b⟫ = ⟪fderiv ℝ Y x b,fderiv ℝ Z x a⟫ := by
  have hc : ContDiffAt ℝ 2 Y x := h.smoothY.contDiffAt.of_le (by simp)
  rw [h.weingarten hx,h.weingarten hx,(hc.isSymmSndFDerivAt (by simp)).eq b a]


end NormalPatch

end Wide

end CapillaryLp

