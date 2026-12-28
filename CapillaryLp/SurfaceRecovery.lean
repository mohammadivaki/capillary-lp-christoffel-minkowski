import CapillaryLp.SupportingDirection

/-! # Recovering the surface and its normal from the support function -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

theorem SphericalEquation.lift_reg (h : SphericalEquation θ k p φ s) :
    C2 (Real.tan θ) (lift s) := fun x hx => (w_cd2 x).mul (h.regular _ hx)

theorem SphericalEquation.lift_robin (h : SphericalEquation θ k p φ s) (hθ : Acute θ) :
    Robin (Real.tan θ) (lift s) := by
  intro x hx
  rw [← mu_iff hθ.tan_pos (h.regular.diff (mem_disk.mpr hx.le)),h.robin _ hx,
    Real.cot_eq_cos_div_sin,Real.tan_eq_sin_div_cos,inv_div]

namespace CapillarySurface

theorem position_of_max (h : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hu : C2 (Real.tan θ) u) (hr : Robin (Real.tan θ) u)
    (hs : Supports (Real.tan θ) Γ (support u)) (hx : x ∈ disk n (Real.tan θ))
    (hq : q ∈ Γ) (he : ⟪q,direction x⟫ = support u x) :
    q = position u x := by
  obtain ⟨z,rfl⟩ := (ambient n).surjective q
  have hh := h.above hq
  rw [vertical_component] at hh
  have hz : z ∈ body (Real.tan θ) u := by
    refine ⟨hh,fun y hy => ?_⟩
    have hl : ⟪ambient n z,direction y⟫ ≤ support u y :=
      (hs _ hy).2 (mem_image_of_mem _ hq)
    rwa [inner_direction,support,div_le_div_iff_of_pos_right (w_pos y)] at hl
  rw [inner_direction,support,div_left_inj₀ (w_pos x).ne'] at he
  exact congrArg (ambient n) (graph_contact hθ.tan_pos hu hr hz hx he)

theorem position_mem (h : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hu : C2 (Real.tan θ) u) (hr : Robin (Real.tan θ) u)
    (hs : Supports (Real.tan θ) Γ (support u)) (hx : x ∈ disk n (Real.tan θ)) :
    position u x ∈ Γ := by
  obtain ⟨q,hq,he⟩ := (hs _ hx).1
  rwa [← h.position_of_max hθ hu hr hs hx hq he]

theorem normal_position (h : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hu : C2 (Real.tan θ) u) (hr : Robin (Real.tan θ) u)
    (hs : Supports (Real.tan θ) Γ (support u)) (hx : x ∈ disk n (Real.tan θ)) :
    ν (position u x) = direction x := by
  refine h.unique_normal hθ (h.position_mem hθ hu hr hs hx) ⟨x,hx,rfl⟩ fun q hq => ?_
  rw [position,inner_direction,plane_point_self]
  exact (hs _ hx).2 (mem_image_of_mem _ hq)

theorem recover (h : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hu : C2 (Real.tan θ) u) (hr : Robin (Real.tan θ) u)
    (hs : Supports (Real.tan θ) Γ (support u)) :
    Γ = sheet (Real.tan θ) u := by
  apply Subset.antisymm
  · intro q hq
    obtain ⟨x,hx,he⟩ := h.normal_mem hθ hq
    refine ⟨x,hx,(h.position_of_max hθ hu hr hs hx hq ?_).symm⟩
    have hl : IsGreatest ((fun z => ⟪z,direction x⟫) '' Γ) ⟪q,direction x⟫ := by
      rw [he]
      refine ⟨mem_image_of_mem _ hq,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      exact (h.outward _ hq).2 _ (h.mem hz)
    exact hl.unique (hs _ hx)
  · rintro _ ⟨x,hx,rfl⟩
    exact h.position_mem hθ hu hr hs hx

theorem normal_image (h : CapillarySurface θ Γ K ν) (hθ : Acute θ) :
    ν '' Γ = normalCap n (Real.tan θ) := by
  apply Subset.antisymm
  · rintro _ ⟨q,hq,rfl⟩
    exact h.normal_mem hθ hq
  intro d hd
  obtain ⟨q,hq,hm⟩ := h.compact.exists_isMaxOn h.connected.nonempty
    (show ContinuousOn (fun p => ⟪p,d⟫) Γ from continuousOn_id.inner continuousOn_const)
  exact ⟨_,hq,h.unique_normal hθ hq hd fun _ hy => hm hy⟩

end CapillarySurface

end CapillaryLp

