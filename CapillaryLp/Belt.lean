import CapillaryLp.Blend
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! # Spherical belts and the angle from the orthogonal complement -/
noncomputable section

open Set Metric Filter Topology MeasureTheory Module
open scoped ENNReal NNReal RealInnerProductSpace Pointwise

namespace CapillaryLp.Steiner

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {K P : ConvexBody V} {x y u v : V} {r s : ℝ} {d j k l : ℕ} {F W : Set V}

variable {L : Submodule ℝ V} {H : ConvexBody L} {ξ : L} {η : Lᗮ} {β : ℝ} {e m : ℕ}

open Real

variable {a b θ : ℝ} {U : Set L} {D : Set Lᗮ} {I : Set ℝ}


def tilt (L : Submodule ℝ V) (x : V) := arcsin ‖L.orthogonalProjectionOnto x‖
def bearing (L : Submodule ℝ V) (x : V) := unit (L.orthogonalProjectionOnto x)

def belt (L : Submodule ℝ V) (U : Set L) (D : Set Lᗮ) (I : Set ℝ) :=
  {v | ∃ ξ ∈ U, ∃ η ∈ D, ∃ β ∈ I, v = blend ξ η β}

theorem tilt_cont (L : Submodule ℝ V) : Continuous (tilt L) :=
  continuous_arcsin.comp L.orthogonalProjectionOnto.continuous.norm

theorem project_blend (ξ : L) (η : Lᗮ) (β : ℝ) :
    L.orthogonalProjectionOnto (blend ξ η β) = sin β • ξ ∧
    Lᗮ.orthogonalProjectionOnto (blend ξ η β) = cos β • η := by
  simp [blend,Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal η.2,
    Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero ξ.2]

theorem blend_coordinates (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hβ : β ∈ angles) :
    tilt L (blend ξ η β) = β ∧ bearing L (blend ξ η β) = ξ ∧ bearing Lᗮ (blend ξ η β) = η := by
  obtain ⟨hl,hr⟩ := project_blend ξ η β
  unfold tilt bearing
  rw [hl,hr,unit_smul (angles_sin hβ) hξ,unit_smul (angles_cos hβ) hη,norm_smul,
    Real.norm_of_nonneg (angles_sin hβ).le,hξ,mul_one,
    arcsin_sin (le_trans (by linarith [pi_pos]) hβ.1.le) hβ.2.le]
  exact ⟨rfl,rfl,rfl⟩

theorem tilt_sin (L : Submodule ℝ V) (hx : ‖x‖ = 1) :
    sin (tilt L x) = ‖L.orthogonalProjectionOnto x‖ :=
  sin_arcsin (by linarith [norm_nonneg (L.orthogonalProjectionOnto x)])
    ((L.norm_orthogonalProjectionOnto_apply_le x).trans_eq hx)

theorem tilt_cos (L : Submodule ℝ V) (hx : ‖x‖ = 1) :
    cos (tilt L x) = ‖Lᗮ.orthogonalProjectionOnto x‖ := by
  apply (sq_eq_sq₀ (cos_nonneg_of_mem_Icc (arcsin_mem_Icc _)) (norm_nonneg _)).mp
  have he := sin_sq_add_cos_sq (tilt L x)
  rw [tilt_sin L hx] at he
  have hh := Submodule.norm_sq_eq_add_norm_sq_projection x L
  rw [hx] at hh
  unfold tilt at he
  linarith only [he,hh]

theorem rebuild (L : Submodule ℝ V) (hx : ‖x‖ = 1) :
    x = blend (bearing L x) (bearing Lᗮ x) (tilt L x) := by
  rw [blend,bearing,bearing,tilt_sin L hx,tilt_cos L hx,← Submodule.coe_smul,
    ← Submodule.coe_smul,norm_smul_unit,norm_smul_unit]
  exact (L.starProjection_add_starProjection_orthogonal x).symm

theorem mem_belt (hu : U ⊆ sphere 0 1) (hd : D ⊆ sphere 0 1) (hi : I ⊆ angles) :
    x ∈ belt L U D I ↔ ‖x‖ = 1 ∧ tilt L x ∈ I ∧ bearing L x ∈ U ∧ bearing Lᗮ x ∈ D := by
  constructor
  · rintro ⟨ξ,hξ,η,hη,β,hβ,rfl⟩
    have h₁ := mem_sphere_zero_iff_norm.mp (hu hξ)
    have h₂ := mem_sphere_zero_iff_norm.mp (hd hη)
    obtain ⟨hl,hr,hs⟩ := blend_coordinates h₁ h₂ (hi hβ)
    rw [hl,hr,hs]
    exact ⟨blend_norm h₁ h₂ _,hβ,hξ,hη⟩
  rintro ⟨hx,hβ,hξ,hη⟩
  exact ⟨_,hξ,_,hη,_,hβ,rebuild L hx⟩

theorem blend_mem_belt (hu : U ⊆ sphere 0 1) (hd : D ⊆ sphere 0 1) (hi : I ⊆ angles)
    (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1) (hβ : β ∈ angles) :
    blend ξ η β ∈ belt L U D I ↔ β ∈ I ∧ ξ ∈ U ∧ η ∈ D := by
  obtain ⟨hl,hr,hs⟩ := blend_coordinates hξ hη hβ
  rw [mem_belt hu hd hi,hl,hr,hs,and_iff_right (blend_norm hξ hη β)]

end CapillaryLp.Steiner
