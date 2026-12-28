import CapillaryLp.AFUnique
import CapillaryLp.LLNUniform

/-! # The capillary theorem via the LLN17 construction -/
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

variable {M : HolderModel n R α 4 ℝ} {N : HolderModel n R α 2 ℝ}
    {J : HolderModel n R α 3 ℝ} {k : ℕ} {φ : E n → ℝ} {p q θ c δ C : ℝ}

namespace LLN

/-- Continuation using the initial solution at q = 1. -/
theorem continuation_from_one (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (ha : 0 < α) (ha' : α < 1)
    (hv : ContDiff ℝ ∞ v) (he : EvenOn (Real.tan θ) v)
    (hs : Solves (Real.tan θ) k 1 (psi k p φ 1) v)
    (M : HolderModel n (Real.tan θ) α 4 ℝ) (N : HolderModel n (Real.tan θ) α 2 ℝ)
    (H : HolderModel n (Real.tan θ) α 3 ℝ) :
    ∃ (O : Operators M N k) (F : FamilySystem O H p φ) (C c δ : ℝ),
      Operators.Margin M k p φ C c δ ∧
      ∀ r > C, SectionSix F hθ r c δ :=
  continuation (common_shift n θ α) hk hkn hp hpk hθ hφ ha ha' hv he hs M N H

end LLN

theorem section_6_lln (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) (ha : 0 < α) (ha' : α < 1)
    (M' : HolderModel n (Real.tan θ) α 4 ℝ) (N' : HolderModel n (Real.tan θ) α 2 ℝ)
    (J' : HolderModel n (Real.tan θ) α 3 ℝ) :
    ∃ (O : Operators M' N' k) (H : FamilySystem O J' p φ) (C c δ : ℝ),
      Operators.Margin M' k p φ C c δ ∧
      ∀ r > C, LLN.SectionSix H hθ r c δ := by
  have h₁ := hφ.power hk hp.le le_rfl
  obtain ⟨v,hv,he,hs⟩ := existence hθ.tan_pos hk hkn le_rfl (hp.trans hpk)
    h₁.smooth h₁.pos h₁.even (h₁.datum hθ)
  exact LLN.continuation_from_one hk hkn hp hpk hθ hφ ha ha' hv he hs M' N' J'

theorem exists_surface_by_lln (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) : ∃ Γ, SurfaceSolution θ k p φ Γ := by
  obtain ⟨O,H,C,c,δ,h,hf⟩ := section_6_lln hk hkn hp hpk hθ hφ
    (by norm_num : (0:ℝ≥0) < 1/2) (by norm_num) (diskModel _ _ _ 4)
      (diskModel _ _ _ 2) (diskModel _ _ _ 3)
  obtain ⟨_,_,_,_,_,_,hd⟩ := hf _ (lt_add_one C)
  obtain ⟨z,hz,hz'⟩ := hd.solution p (right_mem_Icc.mpr hp.le)
  have hz₀ := subset_closure hz
  have heq := (H.closed_zero h.lower hz₀).mp hz'
  rw [psi_end hk hp.le] at heq
  obtain ⟨s,_,hw⟩ := Operators.closed_weak h.lower hkn.le hz₀ heq
  obtain ⟨u,hs,he,hu,_⟩ := hw.smooth_rep hθ hk hkn hp.le hpk hφ
  exact ⟨_,hs.surface_solution hθ (by omega) hkn.le hu he⟩

theorem surface_by_lln (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (hθ : Acute θ) (hφ : Admissible θ k p φ) : ∃! Γ, SurfaceSolution θ k p φ Γ := by
  obtain ⟨Γ,hΓ⟩ := exists_surface_by_lln hk hkn hp hpk hθ hφ
  exact ⟨Γ,hΓ,fun _ h => h.unique_af hΓ hθ hk hkn hp hpk⟩

end CapillaryLp.DiskSpace

namespace CapillaryLp

open Wide

/-- Theorem 1.1 by the degree of Section 6 with the operators of Li, Liu and Nguyen. -/
theorem theorem_1_1_by_lln17 {n k : ℕ} {p θ : ℝ} {Φ : E (n+1) → ℝ}
    (hk : 1 ≤ k) (hkn : k < n) (hp : 1 < p) (hpk : p < k+1)
    (h₀ : 0 < θ) (hπ : θ < Real.pi/2)
    (hΦ : AdmissibleOnCap θ k p Φ) : ∃! Γ, OnCap θ k p Φ Γ := by
  have hθ : Acute θ := ⟨h₀,hπ⟩
  obtain ⟨φ,hφ,he⟩ := hΦ.extend hθ
  obtain ⟨Γ,hΓ⟩ := DiskSpace.exists_surface_by_lln hk hkn hp hpk hθ hφ
  have hs := (onCap_iff hθ he).mpr hΓ
  exact ⟨Γ,hs,fun Λ hΛ => hΛ.unique_af hs hθ hk hkn hp hpk⟩

end CapillaryLp
