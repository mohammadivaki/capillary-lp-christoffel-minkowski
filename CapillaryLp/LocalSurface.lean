import CapillaryLp.GeometricSupport

/-! # Smooth capillary hypersurfaces in local coordinates -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

/-- A local parametrization at q and its local coordinate map. The surface
at the boundary is the part of the parametrization in the closed half-space.
The second fundamental form is positive definite with the outer orientation. -/
structure SurfaceChart (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (q : E (n+1)) where
  center : E n
  X : E n → E (n+1)
  Y : E (n+1) → E n
  N : E n → E (n+1)
  base : X center = q
  coord : Y q = center
  normal : N center = ν q
  smoothX : ContDiffAt ℝ ∞ X center
  smoothY : ContDiffAt ℝ ∞ Y q
  smoothN : ContDiffAt ℝ ∞ N center
  left : ∀ᶠ z in 𝓝 center, Y (X z) = z
  right : ∀ᶠ p in 𝓝[Γ] q, X (Y p) = p ∧ N (Y p) = ν p
  cut : ∀ᶠ z in 𝓝 center, X z ∈ upperHalf n → X z ∈ Γ ∧ N z = ν (X z)
  tangent : ∀ a, ⟪fderiv ℝ X center a,ν q⟫ = 0
  tangentN : ∀ a, ⟪fderiv ℝ N center a,ν q⟫ = 0
  second : ∀ a, a ≠ 0 → 0 < ⟪fderiv ℝ X center a,fderiv ℝ N center a⟫

/-- A compact strictly convex capillary hypersurface, its enclosed body and
its outer unit normal. No global parametrization is prescribed. -/
structure CapillarySurface (θ : ℝ) (Γ : Set (E (n+1))) (K : Solid (n+1))
    (ν : E (n+1) → E (n+1)) : Prop where
  compact : IsCompact Γ
  connected : IsConnected Γ
  contact : (Γ ∩ ground n).Nonempty
  interior : (interior (K : Set (E (n+1)))).Nonempty
  upper : (K : Set (E (n+1))) ⊆ upperHalf n
  boundary : frontier (K : Set (E (n+1))) = Γ ∪ ((K : Set (E (n+1))) ∩ ground n)
  unit : ∀ q ∈ Γ, ‖ν q‖ = 1
  outward : ∀ q ∈ Γ, ν q ∈ supportingNormals K q
  angle : ∀ q ∈ Γ ∩ ground n, ⟪ν q,vertical n⟫ = Real.cos θ
  charts : ∀ q ∈ Γ, Nonempty (SurfaceChart Γ ν q)

theorem tangent_range {A : E n →L[ℝ] E (n+1)} (hd : ‖d‖ = 1)
    (hi : Function.Injective A) (ho : ∀ a, ⟪A a,d⟫ = 0) (he : ⟪e₀,d⟫ = 0) :
    ∃ a, A a = e₀ := by
  let L := Submodule.span ℝ ({d} : Set (E (n+1)))
  have hs : LinearMap.range A.toLinearMap ≤ Lᗮ := by
    rintro _ ⟨a,rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (ho a)
  have heq : LinearMap.range A.toLinearMap = Lᗮ := by
    apply Submodule.eq_of_le_of_finrank_le hs
    let : Fact (Module.finrank ℝ (E (n+1)) = n+1) := ⟨finrank_euclideanSpace_fin⟩
    have hz : d ≠ 0 := norm_ne_zero_iff.mp (by rw [hd]; norm_num)
    rw [LinearMap.finrank_range_of_inj (f:=A.toLinearMap) hi,finrank_euclideanSpace_fin]
    exact (Submodule.finrank_orthogonal_span_singleton (𝕜:=ℝ) (n:=n) hz).le
  change e₀ ∈ LinearMap.range A.toLinearMap
  rw [heq]
  exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr he

namespace SurfaceChart

theorem inj_X (h : SurfaceChart Γ ν q) : Function.Injective (fderiv ℝ h.X h.center) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  by_contra hn
  have hh := h.second a hn
  rw [ha,inner_zero_left] at hh
  exact lt_irrefl _ hh

theorem inj_N (h : SurfaceChart Γ ν q) : Function.Injective (fderiv ℝ h.N h.center) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  by_contra hn
  have hh := h.second a hn
  rw [ha,inner_zero_right] at hh
  exact lt_irrefl _ hh

theorem normal_cont (h : SurfaceChart Γ ν q) : ContinuousWithinAt ν Γ q := by
  have hc : ContinuousAt (h.N ∘ h.Y) q :=
    (show ContinuousAt h.N (h.Y q) by rw [h.coord]; exact h.smoothN.continuousAt).comp
      h.smoothY.continuousAt
  have ht := hc.continuousWithinAt (s:=Γ) |>.tendsto
  rw [Function.comp_apply,h.coord,h.normal] at ht
  exact ht.congr' (h.right.mono fun _ hz => hz.2)

theorem interior_patch (h : SurfaceChart Γ ν q) (hq : 0 < ⟪q,vertical n⟫) :
    ∀ᶠ z in 𝓝 h.center, h.X z ∈ Γ ∧ h.N z = ν (h.X z) := by
  have he : Tendsto (fun z => ⟪h.X z,vertical n⟫) (𝓝 h.center)
      (𝓝 ⟪h.X h.center,vertical n⟫) :=
    (h.smoothX.continuousAt.inner continuousAt_const).tendsto
  rw [h.base] at he
  filter_upwards [he.eventually (lt_mem_nhds hq),h.cut] with z hz hz'
  exact hz' (le_of_lt hz)

end SurfaceChart

end CapillaryLp

