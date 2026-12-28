import CapillaryLp.WideProjection

/-! # The outer normal of the capillary parallel hypersurface -/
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

theorem translated_mem (h : CapillarySurface θ Γ K ν) (hq : q ∈ Γ) :
    translatedNormal θ ν q ∈ cutBall n θ := by
  rw [mem_cutBall,translatedNormal,sub_add_cancel,h.unit _ hq]
  refine ⟨?_,le_rfl⟩
  change 0 ≤ ⟪ν q - Real.cos θ • vertical n,vertical n⟫
  rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
    vertical_unit,one_pow,mul_one]
  exact sub_nonneg.mpr (h.normal_height hq)

theorem offset_mem (h : CapillarySurface θ Γ K ν) (hq : q ∈ Γ) (t : ℝ) :
    capillaryOffset θ ν t q ∈ enlarged K θ t :=
  mem_enlarged.mpr ⟨_,h.mem hq,_,translated_mem h hq,rfl⟩

theorem offset_support (h : CapillarySurface θ Γ K ν) (ht : 0 ≤ t) (hq : q ∈ Γ) :
    ν q ∈ supportingNormals (enlarged K θ t) (capillaryOffset θ ν t q) := by
  refine ⟨offset_mem h hq _,fun p hp => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_enlarged.mp hp
  have hh := real_inner_le_norm (b + Real.cos θ • vertical n) (ν q)
  rw [h.unit _ hq,mul_one,inner_add_left] at hh
  rw [capillaryOffset,inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left]
  refine add_le_add ((h.outward _ hq).2 _ ha) (mul_le_mul_of_nonneg_left ?_ ht)
  rw [translatedNormal,inner_sub_left,real_inner_self_eq_norm_sq,h.unit _ hq,one_pow]
  exact le_sub_iff_add_le.mpr (hh.trans (mem_cutBall.mp hb).2)

theorem offset_projection (h : CapillarySurface θ Γ K ν) (ht : 0 ≤ t) (hq : q ∈ Γ) :
    foot K (raisedPoint θ t (capillaryOffset θ ν t q)) = q := by
  have hu : t • ν q ∈ supportingNormals K q := by
    refine ⟨h.mem hq,fun y hy => ?_⟩
    rw [real_inner_smul_right,real_inner_smul_right]
    exact mul_le_mul_of_nonneg_left ((h.outward _ hq).2 y hy) ht
  rw [raisedPoint,capillaryOffset,translatedNormal,smul_sub,← add_sub_assoc,sub_add_cancel]
  exact foot_add hu

theorem offset_injective (h : CapillarySurface θ Γ K ν) (ht : 0 ≤ t) :
    InjOn (capillaryOffset θ ν t) Γ := by
  intro q hq z hz he
  rw [← offset_projection h ht hq,he,offset_projection h ht hz]

theorem offset_ground (h : CapillarySurface θ Γ K ν) (ht : 0 ≤ t) (hq : q ∈ Γ) :
    capillaryOffset θ ν t q ∈ ground n ↔ q ∈ ground n := by
  change ⟪q + t • translatedNormal θ ν q,vertical n⟫ = 0 ↔ ⟪q,vertical n⟫ = 0
  rw [inner_add_left,real_inner_smul_left]
  constructor
  · intro he
    have hh : 0 ≤ ⟪translatedNormal θ ν q,vertical n⟫ := (mem_cutBall.mp (translated_mem h hq)).1
    linarith only [he,h.above hq,mul_nonneg ht hh]
  · intro he
    rw [he,translatedNormal,inner_sub_left,h.angle _ ⟨hq,he⟩,real_inner_smul_left,
      real_inner_self_eq_norm_sq,vertical_unit,one_pow,mul_one,sub_self,mul_zero,add_zero]


end Wide

end CapillaryLp

