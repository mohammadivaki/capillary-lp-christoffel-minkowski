import CapillaryLp.StereoSolution
import CapillaryLp.WeakPower

/-! # Lemma 6.1 at the initial solution in Section 6 -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α (m+2) ℝ} {N : HolderModel n R α m ℝ}
    {J : HolderModel n R α (m+1) ℝ} {k : ℕ} {F G : X → E n → ℝ}

variable {S : M.Even → N.Even} {z z₀ : M.Even} {φ : E n → ℝ}

variable {θ p : ℝ} {Y₀ : E n → Space n}

def FrechetAtOne (R : ℝ) (α : ℝ≥0) (m k : ℕ) (φ s : E n → ℝ) :=
  FrechetIso (diskModel n R α (m-2+2)) (diskModel n R α (m-2)) (diskModel n R α (m-2+1)) k φ s

open Wide

/-- The compact perturbation argument on the stereographic disk with homogeneous
oblique data. The factor in the target converts the mixed discriminant to σₖ. -/
theorem Background.stereo_second (h : Background (Real.tan θ) k u)
    (hθ : Acute θ) (hr : RangeCondition (Real.tan θ) α)
    (V : HolderModel n (radius θ) α 2 ℝ) (G : HolderModel n (radius θ) α 0 ℝ) :
    HomogeneousIso (Real.tan θ) α 0 (sigmaOperator k u) := by
  obtain ⟨I,_⟩ := LLN.stereoSolution V hθ hr
  obtain ⟨T,_⟩ := LLN.stereoTarget h.high.le G hθ hr
  exact h.hom_second_in_chart hr I T

theorem Background.frechet_both (h : Background (Real.tan θ) k u) (hθ : Acute θ)
    (hr : RangeCondition (Real.tan θ) α) (hφ : EqOn (sigma k u) φ (disk n (Real.tan θ)))
    (hm : m = 2 ∨ m = 4) : FrechetAtOne (Real.tan θ) α m k φ (support u) := by
  have hi := h.stereo_second hθ hr (diskModel _ _ _ 2) (diskModel _ _ _ 0)
  rcases hm with rfl|rfl
  · exact h.frechet _ _ _ hr hφ hi
  exact h.frechet _ _ _ hr hφ (h.upgrade_second hr hi)

theorem lemma_6_1_frechet (hθ : Acute θ) (hk : 1 ≤ k) (hkn : k < n)
    (hα : 0 < α) (hα' : α < 1) (hm : m = 2 ∨ m = 4)
    (hX : GeometricSolution θ k 1 φ Y₀) :
    FrechetAtOne (Real.tan θ) α m k φ (sphericalSupport Y₀) := by
  have hs := hX.solves (by omega) hθ hkn.le
  have h : Background (Real.tan θ) k (affineSupport Y₀) :=
    ⟨hk,hkn,hX.gauss.affine_smooth,hs.cap,hs.pos,affine_even hX.even⟩
  refine h.frechet_both hθ ⟨hθ.tan_pos,hα,hα'⟩ ?_ hm
  intro x hx
  simpa only [sub_self,Real.rpow_zero,one_mul] using hs.eqn x hx

theorem lemma_6_1_start (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (_hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) :
    ∃ Y : E n → Space n, GeometricSolution θ k 1 (psi k p φ 1) Y ∧
      ∀ α : ℝ≥0, 0 < α → α < 1 → ∀ m : ℕ, m = 2 ∨ m = 4 →
        FrechetAtOne (Real.tan θ) α m k (psi k p φ 1) (sphericalSupport Y) := by
  obtain ⟨u,hu,he,hs,_⟩ := section_6_initial_power hk hkn hp hθ hφ
  rw [← funext (psi_start k p φ)] at hs
  have hc := hs.geometric hθ hkn.le (fun _ _ => hu.contDiffAt) he
  exact ⟨_,hc,fun _ ha hb _ hm => lemma_6_1_frechet hθ hk hkn ha hb hm hc⟩

end CapillaryLp.DiskSpace

