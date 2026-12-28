import CapillaryLp.WideJacobian
import CapillaryLp.LocalSurfaceArea

/-! # The capillary local layer as an injective image -/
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

theorem offset_order (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (ht : 0 ≤ t) (ha : a ∈ Γ) (hb : b ∈ Γ)
    (he : capillaryOffset θ ν t a = capillaryOffset θ ν r b) : r ≤ t := by
  have hh := (offset_support h ht hb).2 _ (offset_mem h ha t)
  rw [he,capillaryOffset,capillaryOffset,inner_add_left,inner_add_left,
    real_inner_smul_left,real_inner_smul_left,add_le_add_iff_left] at hh
  rw [translatedNormal,normal_factor (h.unit _ hb)] at hh
  exact le_of_mul_le_mul_right hh (factor_pos hθ (h.unit _ hb))

theorem sweep_injective (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (g : NormalPatch R Γ ν Y Z) : InjOn (sweepMap θ Y Z) (disk n R ×ˢ Ioi 0) := by
  rintro ⟨x,t⟩ ⟨hx,ht⟩ ⟨y,r⟩ ⟨hy,hr⟩ hh
  change 0 < t at ht
  change 0 < r at hr
  have he := congrArg (ambient n) hh
  rw [sweep_apply g hx,sweep_apply g hy] at he
  have ha := g.surface.mapsTo hx
  have hb := g.surface.mapsTo hy
  have htt := le_antisymm (offset_order h hθ ht.le ha hb he) (offset_order h hθ hr.le hb ha he.symm)
  subst r
  exact Prod.ext (g.surface.injOn hx hy (offset_injective h ht.le ha hb he)) rfl

def patchDomain (R θ : ℝ) (Z : E n → E (n+1)) (W : Set (E (n+1))) :=
  (fun x => Z x - Real.cos θ • vertical n) ⁻¹' W ∩ disk n R

theorem patch_subset : patchDomain R θ Z W ⊆ disk n R := inter_subset_right

theorem patch_measurable (g : NormalPatch R Γ ν Y Z) (θ : ℝ) (hW : MeasurableSet W) :
    MeasurableSet (patchDomain R θ Z W) :=
  (((g.smoothZ.continuous.sub continuous_const).measurable hW).inter measurableSet_closedBall)

theorem normal_patch_image (g : NormalPatch R Γ ν Y Z) (θ : ℝ) (W : Set (E (n+1))) :
    Γ ∩ translatedNormal θ ν ⁻¹' W = Y '' patchDomain R θ Z W := by
  ext q
  constructor
  · rintro ⟨hq,hw⟩
    obtain ⟨x,hx,rfl⟩ := g.surface.surjOn hq
    rw [mem_preimage,translatedNormal,g.normal _ hx] at hw
    exact ⟨_,⟨hw,hx⟩,rfl⟩
  · rintro ⟨x,⟨hw,hx⟩,rfl⟩
    exact ⟨g.surface.mapsTo hx,by rw [mem_preimage,translatedNormal,g.normal _ hx]; exact hw⟩

theorem surface_layer (h : CapillarySurface θ Γ K ν) (g : NormalPatch R Γ ν Y Z)
    (W : Set (E (n+1))) (r : ℝ) :
    surfaceLayer θ Γ ν W r =
      ambient n '' (sweepMap θ Y Z '' (patchDomain R θ Z W ×ˢ Ioo 0 r)) := by
  ext q
  constructor
  · rintro ⟨_,p,hp,t,ht,rfl,hw⟩
    obtain ⟨x,hx,rfl⟩ := g.surface.surjOn hp
    rw [translatedNormal,g.normal _ hx] at hw
    exact ⟨_,⟨(x,t),⟨⟨hw,hx⟩,ht⟩,rfl⟩,sweep_apply g hx θ t⟩
  · rintro ⟨_,⟨⟨x,t⟩,⟨⟨hw,hx⟩,ht⟩,rfl⟩,rfl⟩
    rw [sweep_apply g hx]
    have hm := g.surface.mapsTo hx
    refine ⟨enlarged_upper h (le_of_lt ht.1) (offset_mem h hm _),_,hm,t,ht,rfl,?_⟩
    rw [translatedNormal,g.normal _ hx]
    exact hw


end Wide

end CapillaryLp

