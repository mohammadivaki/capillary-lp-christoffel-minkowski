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

/-- Points where `ν` is a supporting unit normal of `K`. -/
def normalLocus (K : Solid (n+1)) (ν : E (n+1) → E (n+1)) : Set (E (n+1)) :=
  {q | ‖ν q‖ = 1 ∧ ν q ∈ supportingNormals K q}

theorem subset_normalLocus (h : CapillarySurface θ Γ K ν) : Γ ⊆ normalLocus K ν :=
  fun q hq => ⟨h.unit q hq,h.outward q hq⟩

/-- Step 2 of Theorem 2.4. Take the inner product of the offset identity with `ν q`. -/
theorem offset_inner (he : capillaryOffset θ ν t q = capillaryOffset θ ν t z)
    (hu : ‖ν q‖ = 1) :
    ⟪q - z,ν q⟫ = t * (⟪ν z,ν q⟫ - 1) := by
  have hd : q - z = t • (ν z - ν q) := by
    calc
      q - z = (capillaryOffset θ ν t q - t • translatedNormal θ ν q) -
          (capillaryOffset θ ν t z - t • translatedNormal θ ν z) := by
        simp only [capillaryOffset,add_sub_cancel_right]
      _ = t • (ν z - ν q) := by
        rw [he,sub_sub_sub_cancel_left,← smul_sub,translatedNormal,translatedNormal,
          sub_sub_sub_cancel_right]
  rw [hd,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,hu,one_pow]

theorem offset_normals_eq (ht : 0 < t) (hq : q ∈ normalLocus K ν) (hz : z ∈ normalLocus K ν)
    (he : capillaryOffset θ ν t q = capillaryOffset θ ν t z) : ν q = ν z := by
  have hn : 0 ≤ ⟪q - z,ν q⟫ := by
    rw [inner_sub_left]
    exact sub_nonneg.mpr (hq.2.2 z hz.2.1)
  have hlo : 1 ≤ ⟪ν z,ν q⟫ := by
    rw [offset_inner he hq.1] at hn
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hn ht)
  have hup := real_inner_le_one_of_norm_eq_one hz.1 hq.1
  exact ((inner_eq_one_iff_of_norm_eq_one hz.1 hq.1).mp (hup.antisymm hlo)).symm

/-- The Gauss map is injective on the strictly convex hypersurface. -/
theorem offset_injective_of_angle (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (ht : 0 < t) :
    InjOn (capillaryOffset θ ν t) Γ := by
  intro q hq z hz he
  exact normal_inj h hθ hq hz (offset_normals_eq ht (subset_normalLocus h hq)
    (subset_normalLocus h hz) he)

/-- The same inner product argument defines the normal on the image without choosing
a parametrization of the hypersurface. -/
theorem offset_injective_on_locus (K : Solid (n+1)) (ν : E (n+1) → E (n+1)) (θ : ℝ)
    (ht : 0 ≤ t) : InjOn (capillaryOffset θ ν t) (normalLocus K ν) := by
  intro q hq z hz he
  rcases ht.eq_or_lt with h₀ | ht'
  · simpa only [← h₀,capillaryOffset,zero_smul,add_zero] using he
  have hn := offset_normals_eq ht' hq hz he
  rw [capillaryOffset,capillaryOffset,translatedNormal,translatedNormal,hn] at he
  exact add_right_cancel he

theorem offset_injective (h : CapillarySurface θ Γ K ν) (ht : 0 ≤ t) :
    InjOn (capillaryOffset θ ν t) Γ :=
  (offset_injective_on_locus K ν θ ht).mono (subset_normalLocus h)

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

