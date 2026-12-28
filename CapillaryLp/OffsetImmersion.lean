import CapillaryLp.WideTransverse

/-! # Immersion of the parallel surface and local coordinates -/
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

variable {C : SurfaceChart Γ ν q}

theorem smooth_retraction (hY : ContDiffAt ℝ ∞ Y x)
    (hi : Function.Injective (fderiv ℝ Y x)) :
    ∃ B : E (n+1) → E n, ContDiffAt ℝ ∞ B (Y x) ∧ ∀ᶠ z in 𝓝 x, B (Y z) = z := by
  let L := ContinuousLinearMap.adjoint (fderiv ℝ Y x)
  have hc : ContDiffAt ℝ ∞ (L ∘ Y) x := L.contDiff.contDiffAt.comp _ hY
  have hh : Function.Injective (fderiv ℝ (L ∘ Y) x) := by
    rw [(L.hasFDerivAt.comp x (hY.differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact adjoint_inj hi
  obtain ⟨G,hG,hl,_⟩ := smooth_inverse_local hc hh
  change ContDiffAt ℝ ∞ G (L (Y x)) at hG
  exact ⟨G ∘ L,hG.comp (Y x) L.contDiff.contDiffAt,hl⟩

theorem chart_offset_base (C : SurfaceChart Γ ν q) (θ t : ℝ) :
    chartOffset C θ t C.center = capillaryOffset θ ν t q := by
  rw [chartOffset,C.base,C.normal]
  rfl

theorem chart_offset_smooth (C : SurfaceChart Γ ν q) (θ t : ℝ) :
    ContDiffAt ℝ ∞ (chartOffset C θ t) C.center :=
  C.smoothX.add ((C.smoothN.sub (contDiffAt_const (c:=Real.cos θ • vertical n))).const_smul t)

theorem chart_offset_deriv (C : SurfaceChart Γ ν q) (θ t : ℝ) (a : E n) :
    fderiv ℝ (chartOffset C θ t) C.center a = fderiv ℝ C.X C.center a +
      t • fderiv ℝ C.N C.center a := by
  have h₁ := (C.smoothX.differentiableAt (by simp)).hasFDerivAt
  have h₂ := (C.smoothN.differentiableAt (by simp)).hasFDerivAt
  have he := h₁.add ((h₂.sub_const (Real.cos θ • vertical n)).const_smul t)
  rw [show fderiv ℝ (chartOffset C θ t) C.center = _ from he.fderiv]
  rfl

theorem chart_offset_second (C : SurfaceChart Γ ν q) (θ : ℝ) (ht : 0 ≤ t) (a : E n)
    (ha : a ≠ 0) : 0 < ⟪fderiv ℝ (chartOffset C θ t) C.center a,fderiv ℝ C.N C.center a⟫ := by
  rw [chart_offset_deriv,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  exact add_pos_of_pos_of_nonneg (C.second _ ha) (mul_nonneg ht (sq_nonneg _))

theorem chart_offset_inj (C : SurfaceChart Γ ν q) (θ : ℝ) (ht : 0 ≤ t) :
    Function.Injective (fderiv ℝ (chartOffset C θ t) C.center) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra hn
  have hp := chart_offset_second C θ ht a hn
  rw [ha,inner_zero_left] at hp
  exact lt_irrefl _ hp

def offsetNormal (K : Solid (n+1)) (ν : E (n+1) → E (n+1)) (θ t : ℝ) :=
  ν ∘ (foot K ∘ raisedPoint θ t)

theorem offset_normal (h : CapillarySurface θ Γ K ν) (ht : 0 ≤ t) (hq : q ∈ Γ) :
    offsetNormal K ν θ t (capillaryOffset θ ν t q) = ν q :=
  congrArg ν (offset_projection h ht hq)

theorem chart_offset_right (h : CapillarySurface θ Γ K ν) (ht : 0 ≤ t) (hq : q ∈ Γ)
    (C : SurfaceChart Γ ν q) {B : E (n+1) → E n}
    (hb : ∀ᶠ z in 𝓝 C.center, B (chartOffset C θ t z) = z) :
    ∀ᶠ y in 𝓝[capillaryOffset θ ν t '' Γ] (capillaryOffset θ ν t q),
      chartOffset C θ t (B y) = y ∧ C.N (B y) = offsetNormal K ν θ t y := by
  let P := foot K ∘ raisedPoint θ t
  have hp : MapsTo P (capillaryOffset θ ν t '' Γ) Γ := by
    rintro _ ⟨z,hz,rfl⟩
    rwa [show P (capillaryOffset θ ν t z) = z from offset_projection h ht hz]
  have hc : Continuous P := (foot_cont K).comp (raisedPoint_cont _ _ _)
  have hh := hc.continuousWithinAt (x:=capillaryOffset θ ν t q) |>.tendsto_nhdsWithin hp
  rw [show P (capillaryOffset θ ν t q) = q from offset_projection h ht hq] at hh
  have hy := C.smoothY.continuousAt.continuousWithinAt (s:=Γ) |>.tendsto
  rw [C.coord] at hy
  filter_upwards [hh.eventually C.right,hh.eventually (hy.eventually hb),
    self_mem_nhdsWithin] with y he hg hm
  obtain ⟨z,hz,rfl⟩ := hm
  rw [show P (capillaryOffset θ ν t z) = z from offset_projection h ht hz] at he hg
  have hx : chartOffset C θ t (C.Y z) = capillaryOffset θ ν t z := by
    rw [chartOffset,he.1,he.2]; rfl
  rw [hx] at hg
  rw [hg,hx,he.2,offset_normal h ht hz]
  exact ⟨rfl,rfl⟩


end Wide

end CapillaryLp

