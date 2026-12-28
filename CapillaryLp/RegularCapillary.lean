import CapillaryLp.TranslatedGauss

/-! # The capillary condition without a curvature assumption -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

open MeasureTheory

variable {p : ℝ} {φ s : E n → ℝ} {Γ : Set (E (n+1))} {X : E n → Space n}

variable {K : Solid (n+1)} {q d e₀ : E (n+1)} {ν : E (n+1) → E (n+1)}

open scoped Pointwise

variable {Y : E n → E (n+1)} {a : E n} {H : ℝ}


/-- A smooth local parametrization cut by the closed half-space. -/
structure RegularChart (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) (q : E (n+1)) where
  center : E n
  X : E n → E (n+1)
  Y : E (n+1) → E n
  base : X center = q
  coord : Y q = center
  smoothX : ContDiffAt ℝ ∞ X center
  smoothY : ContDiffAt ℝ ∞ Y q
  left : ∀ᶠ z in 𝓝 center, Y (X z) = z
  right : ∀ᶠ p in 𝓝[Γ] q, X (Y p) = p
  cut : ∀ᶠ z in 𝓝 center, X z ∈ upperHalf n → X z ∈ Γ
  tangent : ∀ a, ⟪fderiv ℝ X center a,ν q⟫ = 0

/-- Definition 2.1, with the orientation fixed by the normal ν. -/
structure CapillaryHypersurface (θ : ℝ) (Γ : Set (E (n+1))) (ν : E (n+1) → E (n+1)) :
    Prop where
  compact : IsCompact Γ
  connected : IsConnected Γ
  contact : (Γ ∩ ground n).Nonempty
  upper : Γ ⊆ upperHalf n
  normal : ContDiffOn ℝ ∞ ν Γ
  unit : ∀ q ∈ Γ, ‖ν q‖ = 1
  angle : ∀ q ∈ Γ ∩ ground n, ⟪ν q,vertical n⟫ = Real.cos θ
  charts : ∀ q ∈ Γ, Nonempty (RegularChart Γ ν q)

theorem CapillarySurface.regular (h : CapillarySurface θ Γ K ν) :
    CapillaryHypersurface θ Γ ν where
  compact := h.compact
  connected := h.connected
  contact := h.contact
  upper := fun _ hq => h.above hq
  normal := Wide.normal_smooth h
  unit := h.unit
  angle := h.angle
  charts q hq := by
    obtain ⟨C⟩ := h.charts q hq
    exact ⟨⟨C.center,C.X,C.Y,C.base,C.coord,C.smoothX,C.smoothY,C.left,
      C.right.mono fun _ he => he.1,C.cut.mono fun _ he hu => (he hu).1,C.tangent⟩⟩

theorem RegularChart.rank (C : RegularChart Γ ν q) :
    Function.Injective (fderiv ℝ C.X C.center) := by
  have hh : ContDiffAt ℝ ∞ C.Y (C.X C.center) := by rw [C.base]; exact C.smoothY
  have hd := (hh.differentiableAt (by simp)).hasFDerivAt.comp C.center
    (C.smoothX.differentiableAt (by simp)).hasFDerivAt
  have he := (hd.congr_of_eventuallyEq
    (show id =ᶠ[𝓝 C.center] C.Y ∘ C.X from C.left.mono fun _ h => h.symm)).unique
      (hasFDerivAt_id _)
  intro x y heq
  have hx := DFunLike.congr_fun he x
  have hy := DFunLike.congr_fun he y
  rw [ContinuousLinearMap.comp_apply,heq] at hx
  exact hx.symm.trans hy

theorem CapillaryHypersurface.transverse (h : CapillaryHypersurface θ Γ ν)
    (hθ : Wide.Angle θ) (hq : q ∈ Γ ∩ ground n) (C : RegularChart Γ ν q) :
    ∃ a : E n, 0 < ⟪fderiv ℝ C.X C.center a,vertical n⟫ := by
  have ho : ⟪vertical n - Real.cos θ • ν q,ν q⟫ = 0 := by
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,h.unit q hq.1,
      real_inner_comm (ν q),h.angle q hq,one_pow,mul_one,sub_self]
  obtain ⟨a,ha⟩ := tangent_range (h.unit q hq.1) C.rank C.tangent ho
  refine ⟨a,?_⟩
  rw [ha,inner_sub_left,real_inner_smul_left,h.angle q hq,real_inner_self_eq_norm_sq,
    vertical_unit,one_pow]
  nlinarith [mul_pos (sub_pos.mpr hθ.upper) (show 0 < 1 + Real.cos θ by linarith [hθ.lower])]

theorem CapillaryHypersurface.tangent (h : CapillaryHypersurface θ Γ ν)
    {A : E n →L[ℝ] E (n+1)} (hm : MapsTo Y Ω Γ) (hx : x ∈ Ω)
    (hu : UniqueDiffWithinAt ℝ Ω x) (hd : HasFDerivWithinAt Y A Ω x) (a : E n) :
    ⟪A a,ν (Y x)⟫ = 0 := by
  obtain ⟨C⟩ := h.charts _ (hm hx)
  have hc : HasFDerivAt C.X (fderiv ℝ C.X C.center) (C.Y (Y x)) := by
    rw [C.coord]
    exact (C.smoothX.differentiableAt (by simp)).hasFDerivAt
  have ht := hd.continuousWithinAt.tendsto_nhdsWithin hm
  have hg := hc.comp_hasFDerivWithinAt x
    ((C.smoothY.differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt x hd)
  have he := hu.eq hd (hg.congr_of_eventuallyEq ((ht.eventually C.right).mono fun _ he => he.symm)
    (by simp [C.coord,C.base]))
  rw [he,ContinuousLinearMap.comp_apply,C.tangent]


end CapillaryLp

