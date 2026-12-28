import CapillaryLp.GeometricSupport
import CapillaryLp.GroundReflection

/-! # The standard coordinate vector and the two reflections -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

theorem vertical_last (n : ℕ) : vertical n = e (Fin.last n) := by
  apply PiLp.ext
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [vertical,ambient_last]
    simp [e]
  · rw [vertical,ambient_castSucc]
    simp [e,Fin.castSucc_ne_last]

theorem height_last (q : E (n+1)) : ⟪q,vertical n⟫ = q (Fin.last n) := by
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  exact (vertical_component z).trans (ambient_last z).symm

theorem upperHalf_standard (n : ℕ) :
    upperHalf n = {q : E (n+1) | 0 ≤ q (Fin.last n)} := by
  ext q
  simp [upperHalf,height_last]

theorem reflection_last (q : E (n+1)) :
    horizontalReflection q (Fin.last n) = q (Fin.last n) := by
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  rw [reflection_ambient,ambient_last,ambient_last]
  rfl

theorem reflection_castSucc (q : E (n+1)) (i : Fin n) :
    horizontalReflection q i.castSucc = - q i.castSucc := by
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  rw [reflection_ambient,ambient_castSucc,ambient_castSucc]
  rfl

theorem mirror_last (q : E (n+1)) :
    Double.mirror q (Fin.last n) = - q (Fin.last n) := by
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  rw [Double.mirror_apply,ambient_last,ambient_last]

theorem mirror_castSucc (q : E (n+1)) (i : Fin n) :
    Double.mirror q i.castSucc = q i.castSucc := by
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  rw [Double.mirror_apply,ambient_castSucc,ambient_castSucc]


end CapillaryLp

