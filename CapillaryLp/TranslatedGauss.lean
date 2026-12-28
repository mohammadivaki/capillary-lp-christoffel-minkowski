import CapillaryLp.ModelSurface

/-! # The capillary Gauss map and the support in Definition 2.2 -/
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


def inverseNormal (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) :=
  Function.invFunOn (translatedNormal θ ν) Γ

def capSupport (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (q : E (n+1)) :=
  ⟪inverseNormal θ Γ ν q,translate θ q⟫

theorem translate_normal (θ : ℝ) (ν : E (n+1) → E (n+1)) (q : E (n+1)) :
    translate θ (translatedNormal θ ν q) = ν q := sub_add_cancel _ _

theorem translated_normal_bijective (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) :
    BijOn (translatedNormal θ ν) Γ (unitCap n θ) := by
  have hb := normal_bijective h hθ
  refine ⟨fun p hp => ?_,fun _ ha _ hb' he => hb.injOn ha hb' (sub_left_inj.mp he),fun q hq => ?_⟩
  · rw [← translate_iff,translate_normal]
    exact hb.mapsTo hp
  · obtain ⟨p,hp,he⟩ := hb.surjOn (translate_iff.mpr hq)
    exact ⟨p,hp,by rw [translatedNormal,he,translate,add_sub_cancel_right]⟩

theorem inverse_left (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hq : q ∈ Γ) :
    inverseNormal θ Γ ν (translatedNormal θ ν q) = q :=
  (translated_normal_bijective h hθ).injOn.leftInvOn_invFunOn hq

theorem inverse_right (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hq : q ∈ unitCap n θ) :
    inverseNormal θ Γ ν q ∈ Γ ∧ translatedNormal θ ν (inverseNormal θ Γ ν q) = q :=
  Function.invFunOn_pos ((translated_normal_bijective h hθ).surjOn hq)

theorem normal_inverse (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hq : q ∈ unitCap n θ) :
    ν (inverseNormal θ Γ ν q) = translate θ q := by
  rw [← translate_normal θ ν, (inverse_right h hθ hq).2]

theorem normal_smooth (h : CapillarySurface θ Γ K ν) : ContDiffOn ℝ ∞ ν Γ := by
  intro p hp
  obtain ⟨C⟩ := h.charts _ hp
  have hh := C.smoothN
  rw [← C.coord] at hh
  refine (hh.comp p C.smoothY).contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hp
  filter_upwards [C.right] with q hq
  exact hq.2.symm

theorem project_on_cap (hθ : Angle θ) (hq : q ∈ unitCap n θ) :
    project (translate θ q) ∈ disk n (radius θ) ∧
      stereo (project (translate θ q)) = translate θ q ∧
        ContDiffAt ℝ ∞ (project ∘ translate θ) q := by
  obtain ⟨x,hx,rfl⟩ := (model_bijective n hθ).surjOn hq
  rw [translate_model,project_stereo]
  refine ⟨hx,rfl,ContDiffAt.comp _ ?_ (contDiffAt_id.add contDiffAt_const)⟩
  rw [translate_model]
  exact project_smooth _

theorem inverse_smooth (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) :
    ContDiffOn ℝ ∞ (inverseNormal θ Γ ν) (unitCap n θ) := by
  obtain ⟨Y,hY⟩ := parametrization h hθ
  refine ContDiffOn.congr (f:=Y ∘ (project ∘ translate θ)) ?_ ?_
  · exact fun q hq => (hY.smoothY.contDiffAt.comp q
      (project_on_cap hθ hq).2.2).contDiffWithinAt
  · intro q hq
    obtain ⟨hx,he,_⟩ := project_on_cap hθ hq
    exact (normal_bijective h hθ).injOn (inverse_right h hθ hq).1 (hY.surface.mapsTo hx)
      ((normal_inverse h hθ hq).trans ((hY.normal _ hx).trans he).symm)

/-- The capillary Gauss map is a smooth bijection with smooth inverse up to the rim. -/
theorem gauss_diffeomorphism (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) :
    BijOn (translatedNormal θ ν) Γ (unitCap n θ) ∧
    InvOn (inverseNormal θ Γ ν) (translatedNormal θ ν) Γ (unitCap n θ) ∧
    ContDiffOn ℝ ∞ (translatedNormal θ ν) Γ ∧
    ContDiffOn ℝ ∞ (inverseNormal θ Γ ν) (unitCap n θ) :=
  ⟨translated_normal_bijective h hθ,⟨fun _ hq => inverse_left h hθ hq,fun _ hq =>
    (inverse_right h hθ hq).2⟩,(normal_smooth h).sub contDiffOn_const,inverse_smooth h hθ⟩

theorem support_smooth (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) :
    ContDiffOn ℝ ∞ (capSupport θ Γ ν) (unitCap n θ) :=
  (inverse_smooth h hθ).inner ℝ (contDiffOn_id.add contDiffOn_const)

theorem support_max (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hq : q ∈ unitCap n θ) :
    IsGreatest ((fun p => ⟪p,translate θ q⟫) '' Γ) (capSupport θ Γ ν q) ∧
    IsGreatest ((fun p => ⟪p,translate θ q⟫) '' (K : Set (E (n+1)))) (capSupport θ Γ ν q) := by
  have hm := (inverse_right h hθ hq).1
  have hs := h.outward _ hm
  rw [normal_inverse h hθ hq] at hs
  refine ⟨⟨⟨_,hm,rfl⟩,?_⟩,⟨⟨_,hs.1,rfl⟩,?_⟩⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact hs.2 _ (h.mem hp)
  · rintro _ ⟨p,hp,rfl⟩
    exact hs.2 _ hp


end Wide

end CapillaryLp

