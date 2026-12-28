import CapillaryLp.SmoothGauss

/-! # The inverse Gauss parametrization of a strictly convex capillary hypersurface -/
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

namespace CapillarySurface

theorem on_floor (h : CapillarySurface θ Γ K ν) (hθ : Acute θ) (hq : q ∈ Γ) :
    ⟪q,vertical n⟫ = 0 ↔ ⟪ν q,vertical n⟫ = Real.cos θ :=
  Wide.floor_iff h (Wide.of_acute hθ) hq

theorem gauss_coordinates (h : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hX : Smooth (Real.tan θ) X)
    (hm : MapsTo (ambient n ∘ X) (disk n (Real.tan θ)) Γ)
    (hn : ∀ x ∈ disk n (Real.tan θ), ν (ambient n (X x)) = direction x) :
    Gauss (Real.tan θ) X := by
  have hf (x) (hx : x ∈ disk n (Real.tan θ)) (a : E n) :
      dot (fderiv ℝ X x a) (normal x) = 0 ∧
        (a ≠ 0 → 0 < dot (fderiv ℝ X x a) (fderiv ℝ normal x a)) := by
    obtain ⟨C⟩ := h.charts _ (hm hx)
    have hd := (ambient n).hasFDerivAt.comp x ((hX _ hx).differentiableAt (by simp)).hasFDerivAt
    have hh := C.forms hθ.tan_pos hx hd.differentiableAt hm hn a
    rwa [hd.fderiv,ContinuousLinearMap.comp_apply,ContinuousLinearEquiv.coe_coe,D_direction,
      direction,ambient_inner,ambient_inner] at hh
  refine ⟨hX,fun x hx a => (hf x hx a).1,fun x hx a => (hf x hx a).2,?_⟩
  intro x hx
  have hx' := mem_disk.mpr hx.le
  rw [← vertical_component,h.on_floor hθ (q:=ambient n (X x)) (hm hx'),hn x hx',direction_vertical,inv_w_eq hx,
    Real.inv_sqrt_one_add_tan_sq hθ.cos_pos]

theorem gauss_exists (h : CapillarySurface θ Γ K ν) (hθ : Acute θ) :
    ∃ X : E n → Space n, Gauss (Real.tan θ) X ∧
      MapsTo (ambient n ∘ X) (disk n (Real.tan θ)) Γ ∧
      ∀ x ∈ disk n (Real.tan θ), ν (ambient n (X x)) = direction x := by
  obtain ⟨Y,hY,hm,he⟩ := h.inverse_exists hθ
  let X := (ambient n).symm ∘ Y
  have hX : Smooth (Real.tan θ) X := fun _ _ =>
    ((ambient n).symm.contDiff.comp hY).contDiffAt
  have hm' : MapsTo (ambient n ∘ X) (disk n (Real.tan θ)) Γ := by
    simpa [X,Function.comp_def] using hm
  have he' : ∀ x ∈ disk n (Real.tan θ), ν (ambient n (X x)) = direction x := by
    simpa [X] using he
  exact ⟨_,h.gauss_coordinates hθ hX hm' he',hm',he'⟩

end CapillarySurface

end CapillaryLp

