import CapillaryLp.NormalInjective
import CapillaryLp.Extension

/-! # Smoothness of the inverse Gauss map up to the boundary -/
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

variable {Z : E n → E (n+1)}

theorem pullback_smooth (h : CapillarySurface θ Γ K ν) (hi : InjOn ν Γ)
    (hZ : Smooth R Z) (hm : MapsTo Y (disk n R) Γ)
    (he : ∀ x ∈ disk n R, ν (Y x) = Z x) :
    ContDiffOn ℝ ∞ Y (disk n R) := by
  intro x hx
  obtain ⟨F,hF,hl⟩ := h.local_normal_inverse (hm hx)
  rw [he _ hx] at hF
  rw [eventually_nhdsWithin_iff] at hl
  obtain ⟨U,hu,hU,hxU⟩ := _root_.mem_nhds_iff.mp hl
  have hc := (h.compact.diff hU).image_of_continuousOn (h.normal_cont.mono sdiff_subset)
  have hn : Z x ∉ ν '' (Γ \ U) := by
    rintro ⟨p,hp,hp'⟩
    exact hp.2 ((hi hp.1 (hm hx) (hp'.trans (he _ hx).symm)).symm ▸ hxU)
  have ht := (hZ x hx).continuousAt.continuousWithinAt
    (s:=disk n R) |>.tendsto
  refine (hF.comp x (hZ x hx)).contDiffWithinAt.congr_of_eventuallyEq_of_mem
    ?_ hx
  filter_upwards [ht.eventually (hc.isClosed.isOpen_compl.eventually_mem hn),
    self_mem_nhdsWithin] with y hy hy'
  have hU' : Y y ∈ U := by
    by_contra hb
    exact hy ⟨_,⟨hm hy',hb⟩,he y hy'⟩
  have hf : F (ν (Y y)) = Y y := hu hU' (hm hy')
  rw [he _ hy'] at hf
  exact hf.symm

theorem pullback_exists (h : CapillarySurface θ Γ K ν) (hi : InjOn ν Γ)
    (hR : 0 < R) (hZ : Smooth R Z) (hm : MapsTo Z (disk n R) (ν '' Γ)) :
    ∃ Y : E n → E (n+1), ContDiff ℝ ∞ Y ∧ MapsTo Y (disk n R) Γ ∧
      ∀ x ∈ disk n R, ν (Y x) = Z x := by
  let G := Function.invFunOn ν Γ ∘ Z
  have hg (x : E n) (hx : x ∈ disk n R) : G x ∈ Γ ∧ ν (G x) = Z x := by
    exact Function.invFunOn_pos (hm hx)
  have hd := h.pullback_smooth hi hZ (Y:=G) (fun _ hx => (hg _ hx).1) (fun _ hx => (hg _ hx).2)
  obtain ⟨Y,hY,he⟩ := extend_disk (m:=⊤) hR hd
  refine ⟨Y,hY,fun x hx => ?_,fun x hx => ?_⟩
  · rw [he hx]
    exact (hg _ hx).1
  · rw [he hx]
    exact (hg _ hx).2

theorem inverse_exists (h : CapillarySurface θ Γ K ν) (hθ : Acute θ) :
    ∃ Y : E n → E (n+1), ContDiff ℝ ∞ Y ∧ MapsTo Y (disk n (Real.tan θ)) Γ ∧
      ∀ x ∈ disk n (Real.tan θ), ν (Y x) = direction x := by
  refine h.pullback_exists (h.normal_inj hθ) hθ.tan_pos (fun _ _ => (direction_smooth n).contDiffAt) ?_
  rw [h.normal_image hθ]
  exact fun _ hx => mem_image_of_mem _ hx

end CapillarySurface

end CapillaryLp

