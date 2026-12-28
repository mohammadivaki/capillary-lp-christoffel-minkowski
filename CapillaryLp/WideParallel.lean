import CapillaryLp.OffsetImmersion

/-! # The capillary parallel hypersurface for contact angles between zero and π -/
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

theorem offset_cont (h : CapillarySurface θ Γ K ν) (t : ℝ) :
    ContinuousOn (capillaryOffset θ ν t) Γ :=
  continuousOn_id.add ((h.normal_cont.sub continuousOn_const).const_smul t)

theorem offset_chart (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (ht : 0 ≤ t) (hq : q ∈ Γ) :
    Nonempty (SurfaceChart (capillaryOffset θ ν t '' Γ) (offsetNormal K ν θ t)
      (capillaryOffset θ ν t q)) := by
  obtain ⟨C⟩ := h.charts _ hq
  obtain ⟨B,hB,hb⟩ := smooth_retraction (chart_offset_smooth C θ t) (chart_offset_inj C θ ht)
  have he := hb.self_of_nhds
  rw [chart_offset_base] at he hB
  have hn := offset_normal h ht hq
  refine ⟨⟨C.center,chartOffset C θ t,B,C.N,chart_offset_base C θ t,he,C.normal.trans hn.symm,
    chart_offset_smooth C θ t,hB,C.smoothN,hb,chart_offset_right h ht hq C hb,?_,?_,?_,
    chart_offset_second C θ ht⟩⟩
  · filter_upwards [chart_cut h hθ ht hq C] with z hz
    intro hm
    obtain ⟨hx,hy⟩ := hz hm
    have hh : chartOffset C θ t z = capillaryOffset θ ν t (C.X z) := by
      rw [chartOffset,hy]
      rfl
    rw [hh]
    exact ⟨mem_image_of_mem _ hx,hy.trans (offset_normal h ht hx).symm⟩
  · intro a
    rw [chart_offset_deriv,hn,inner_add_left,real_inner_smul_left,C.tangent,C.tangentN,
      mul_zero,add_zero]
  · intro a
    rw [hn,C.tangentN]

theorem offset_surface (hn : 0 < n) (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (ht : 0 < t) :
    CapillarySurface θ (capillaryOffset θ ν t '' Γ) (enlarged K θ t) (offsetNormal K ν θ t) where
  compact := h.compact.image_of_continuousOn (offset_cont h t)
  connected := h.connected.image _ (offset_cont h t)
  contact := by
    obtain ⟨q,hq,hh⟩ := h.contact
    exact ⟨_,mem_image_of_mem _ hq,(offset_ground h ht.le hq).mpr hh⟩
  interior := h.interior.mono (interior_mono (enlarged_subset K θ t))
  upper := enlarged_upper h ht.le
  boundary := boundary hn h hθ ht
  unit := by
    rintro _ ⟨q,hq,rfl⟩
    rw [offset_normal h ht.le hq,h.unit _ hq]
  outward := by
    rintro _ ⟨q,hq,rfl⟩
    rw [offset_normal h ht.le hq]
    exact offset_support h ht.le hq
  angle := by
    rintro _ ⟨⟨q,hq,rfl⟩,hh⟩
    rw [offset_normal h ht.le hq]
    exact h.angle _ ⟨hq,(offset_ground h ht.le hq).mp hh⟩
  charts := by
    rintro _ ⟨q,hq,rfl⟩
    exact offset_chart h hθ ht.le hq

/-- Theorem 2.4 in the full angle range of Definition 2.1. The equality
with the Minkowski sum is the definition of the body on the left. -/
theorem theorem_2_4 (hn : 0 < n) (h₀ : 0 < θ) (hπ : θ < Real.pi)
    (h : CapillarySurface θ Γ K ν) (ht : 0 < t) :
    CapillarySurface θ (capillaryOffset θ ν t '' Γ) (K + t • cutBall n θ)
        (offsetNormal K ν θ t) ∧
      (↑(K + t • cutBall n θ) : Set (E (n+1))) = shiftedParallel K θ t ∩ upperHalf n ∧
      InjOn (capillaryOffset θ ν t) Γ ∧
      ∀ q ∈ Γ, offsetNormal K ν θ t (capillaryOffset θ ν t q) = ν q :=
  ⟨offset_surface hn h ⟨h₀,hπ⟩ ht,cut hn h ⟨h₀,hπ⟩ ht,offset_injective h ht.le,
    fun _ hq => offset_normal h ht.le hq⟩


end Wide

end CapillaryLp

