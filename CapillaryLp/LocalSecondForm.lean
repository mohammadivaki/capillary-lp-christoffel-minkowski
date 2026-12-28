import CapillaryLp.SurfaceRecovery

/-! # The second fundamental form in arbitrary local coordinates -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

theorem direction_smooth (n : ℕ) : ContDiff ℝ ∞ (direction (n:=n)) :=
  (ambient n).contDiff.comp (normal_smooth n)

theorem direction_diff (x : E n) : DifferentiableAt ℝ direction x :=
  (direction_smooth n).differentiable (by simp) x

theorem D_direction (x a : E n) :
    fderiv ℝ direction x a = ambient n (fderiv ℝ normal x a) := by
  have hh := (ambient n).hasFDerivAt.comp x
    ((normal_smooth n).differentiable (by simp) x).hasFDerivAt
  change fderiv ℝ (ambient n ∘ normal) x a = _
  rw [hh.fderiv]
  rfl

theorem D_position_ambient (hu : ContDiffAt ℝ 2 u x) (a : E n) :
    fderiv ℝ (position u) x a = ambient n (fderiv ℝ (point u) x a) := by
  have hh := (ambient n).hasFDerivAt.comp x
    ((point_reg hu).differentiableAt one_ne_zero).hasFDerivAt
  change fderiv ℝ (ambient n ∘ point u) x a = _
  rw [hh.fderiv]
  rfl

theorem D_direction_ne (x : E n) {a : E n} (ha : a ≠ 0) : fderiv ℝ direction x a ≠ 0 := by
  have hh := metric_pos x ha
  rw [metric,← ambient_inner,← D_direction] at hh
  intro he
  rw [he,inner_zero_left] at hh
  exact lt_irrefl _ hh

theorem second_ambient (hu : ContDiffAt ℝ 2 u x) (a b : E n) :
    ⟪fderiv ℝ (position u) x a,fderiv ℝ direction x b⟫ = D2 u x a b / w x := by
  rw [D_position_ambient hu,D_direction,ambient_inner,second_form hu]

theorem disk_deriv_near {F G : E n → E (n+1)} (hR : 0 < R) (hx : x ∈ disk n R)
    (hf : DifferentiableAt ℝ F x) (hg : DifferentiableAt ℝ G x)
    (he : F =ᶠ[𝓝[disk n R] x] G) : fderiv ℝ F x = fderiv ℝ G x := by
  have hd := he.fderivWithin_eq_of_mem (𝕜:=ℝ) hx
  rwa [hf.fderivWithin (disk_unique n hR _ hx),hg.fderivWithin (disk_unique n hR _ hx)] at hd

theorem SurfaceChart.transition_to {Z Y : E n → E (n+1)} (C : SurfaceChart Γ ν (Y x))
    (hR : 0 < R) (hx : x ∈ disk n R) (hY : DifferentiableAt ℝ Y x)
    (hm : MapsTo Y (disk n R) Γ) (hn : ∀ y ∈ disk n R, ν (Y y) = Z y)
    (hz : DifferentiableAt ℝ Z x) (hi : ∀ a ≠ 0, fderiv ℝ Z x a ≠ 0) :
    ∃ B : E n ≃ₗ[ℝ] E n, ∀ a, fderiv ℝ C.X C.center (B a) = fderiv ℝ Y x a ∧
      fderiv ℝ C.N C.center (B a) = fderiv ℝ Z x a := by
  have ht := hY.continuousAt.continuousWithinAt.tendsto_nhdsWithin hm
  let B₀ := C.Y ∘ Y
  have he : B₀ x = C.center := C.coord
  have hd : DifferentiableAt ℝ B₀ x :=
    (C.smoothY.differentiableAt (by simp)).comp x hY
  have hc : DifferentiableAt ℝ C.X (B₀ x) := by
    rw [he]
    exact C.smoothX.differentiableAt (by simp)
  have hn' : DifferentiableAt ℝ C.N (B₀ x) := by
    rw [he]
    exact C.smoothN.differentiableAt (by simp)
  have hh := ht.eventually C.right
  have h₁ := disk_deriv_near hR hx (hc.comp x hd) hY (hh.mono fun _ hy => hy.1)
  have h₂ := disk_deriv_near hR hx (hn'.comp x hd) hz (by
    filter_upwards [hh,self_mem_nhdsWithin] with y hy hy'
    exact hy.2.trans (hn _ hy'))
  rw [fderiv_comp _ hc hd,he] at h₁
  rw [fderiv_comp _ hn' hd,he] at h₂
  let A := (fderiv ℝ B₀ x).toLinearMap
  have hiA : Function.Injective A := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro a ha
    by_contra hb
    apply hi a hb
    rw [← h₂,ContinuousLinearMap.comp_apply,show fderiv ℝ B₀ x a = 0 from ha,map_zero]
  let B := LinearEquiv.ofBijective A ⟨hiA,LinearMap.injective_iff_surjective.mp hiA⟩
  exact ⟨B,fun a => ⟨DFunLike.congr_fun h₁ a,DFunLike.congr_fun h₂ a⟩⟩

theorem SurfaceChart.transition {Y : E n → E (n+1)} (C : SurfaceChart Γ ν (Y x))
    (hR : 0 < R) (hx : x ∈ disk n R) (hY : DifferentiableAt ℝ Y x)
    (hm : MapsTo Y (disk n R) Γ) (hn : ∀ y ∈ disk n R, ν (Y y) = direction y) :
    ∃ B : E n ≃ₗ[ℝ] E n, ∀ a, fderiv ℝ C.X C.center (B a) = fderiv ℝ Y x a ∧
      fderiv ℝ C.N C.center (B a) = fderiv ℝ direction x a :=
  C.transition_to hR hx hY hm hn (direction_diff x) (fun _ ha => D_direction_ne _ ha)

theorem SurfaceChart.forms {Y : E n → E (n+1)} (C : SurfaceChart Γ ν (Y x))
    (hR : 0 < R) (hx : x ∈ disk n R) (hY : DifferentiableAt ℝ Y x)
    (hm : MapsTo Y (disk n R) Γ) (hn : ∀ y ∈ disk n R, ν (Y y) = direction y) (a : E n) :
    ⟪fderiv ℝ Y x a,direction x⟫ = 0 ∧
      (a ≠ 0 → 0 < ⟪fderiv ℝ Y x a,fderiv ℝ direction x a⟫) := by
  obtain ⟨B,hB⟩ := C.transition hR hx hY hm hn
  obtain ⟨h₁,h₂⟩ := hB a
  refine ⟨by rw [← h₁,← hn _ hx]; exact C.tangent (B a), fun ha => ?_⟩
  have hb : B a ≠ 0 := fun h => ha (B.injective (h.trans (map_zero B).symm))
  rw [← h₁,← h₂]
  exact C.second _ hb

theorem SurfaceChart.hessian_pos (C : SurfaceChart Γ ν (position u x))
    (hR : 0 < R) (hx : x ∈ disk n R) (hu : ContDiffAt ℝ 2 u x)
    (hm : MapsTo (position u) (disk n R) Γ)
    (hn : ∀ y ∈ disk n R, ν (position u y) = direction y)
    {a : E n} (ha : a ≠ 0) : 0 < D2 u x a a := by
  have hp := (C.forms hR hx (position_diff hu) hm hn a).2 ha
  rw [second_ambient hu] at hp
  exact (div_pos_iff_of_pos_right (w_pos x)).mp hp

theorem CapillarySurface.lift_cap (h : CapillarySurface θ Γ K ν) (hθ : Acute θ)
    (hs : Supports (Real.tan θ) Γ s) (he : SphericalEquation θ k p φ s) :
    Cap (Real.tan θ) (lift s) := by
  have hr := he.lift_robin hθ
  have hl : Supports (Real.tan θ) Γ (support (lift s)) := by rwa [support_lift]
  have hm : MapsTo (position (lift s)) (disk n (Real.tan θ)) Γ :=
    fun _ hx => h.position_mem hθ he.lift_reg hr hl hx
  refine ⟨he.lift_reg,?_,hr⟩
  intro x hx a ha
  obtain ⟨C⟩ := h.charts _ (hm hx)
  exact C.hessian_pos hθ.tan_pos hx (he.lift_reg _ hx) hm
    (fun _ hy => h.normal_position hθ he.lift_reg hr hl hy) ha

end CapillaryLp

