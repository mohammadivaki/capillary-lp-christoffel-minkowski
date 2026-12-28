import CapillaryLp.ModelWeight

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
  obtain ⟨B,hB,hb⟩ := smooth_retraction (chart_offset_smooth C θ t) (chart_offset_inj_principal h hθ hq C ht)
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

/-- Steps 5 and 6. At a point of the rim, approach from the interior of Σ
and pass to the limit under φₜ. -/
theorem offset_closure (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (ht : 0 < t) :
    closure (frontier (cutBody h t : Set (E (n+1))) \ ground n) =
      capillaryOffset θ ν t '' Γ := by
  rw [cut_above h hθ ht]
  have hc := (h.compact.image_of_continuousOn (offset_cont h t)).isClosed
  refine Subset.antisymm (closure_minimal (image_mono sdiff_subset) hc) ?_
  rintro _ ⟨x,hx,rfl⟩
  by_cases hg : x ∈ ground n
  · obtain ⟨C⟩ := h.charts _ hx
    obtain ⟨a,ha,_⟩ := inward h hθ ⟨hx,hg⟩ C
    have hl : Tendsto (fun s : ℝ => C.center + s • a) (𝓝[>] 0) (𝓝 C.center) := by
      simpa using (line_deriv C.center a 0).continuousAt.continuousWithinAt (s:=Ioi 0) |>.tendsto
    have hi : ∀ᶠ s : ℝ in 𝓝[>] 0, C.X (C.center + s • a) ∈ Γ \ ground n := by
      filter_upwards [rise_along (C.smoothX.differentiableAt (by simp)) ha,
        hl.eventually C.cut] with s hs he
      change ⟪x,vertical n⟫ = 0 at hg
      rw [C.base,hg] at hs
      exact ⟨(he hs.le).1,hs.ne'⟩
    have hz : Tendsto (fun s : ℝ => C.X (C.center + s • a)) (𝓝[>] 0) (𝓝[Γ] x) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,hi.mono fun _ hy => hy.1⟩
      simpa only [C.base,Function.comp_def] using C.smoothX.continuousAt.tendsto.comp hl
    exact mem_closure_of_tendsto ((offset_cont h t _ hx).tendsto.comp hz)
      (hi.mono fun _ hy => mem_image_of_mem _ hy)
  exact subset_closure (mem_image_of_mem _ ⟨hx,hg⟩)

theorem cut_body_boundary (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (ht : 0 < t) :
    frontier (cutBody h t : Set (E (n+1))) =
      capillaryOffset θ ν t '' Γ ∪ ((cutBody h t : Set (E (n+1))) ∩ ground n) := by
  rw [← offset_closure h hθ ht]
  refine Subset.antisymm (fun q hq => ?_) (union_subset
    (closure_minimal sdiff_subset isClosed_frontier) ?_)
  · by_cases hg : q ∈ ground n
    · exact Or.inr ⟨(cutBody h t).isClosed.frontier_subset hq,hg⟩
    exact Or.inl (subset_closure ⟨hq,hg⟩)
  · rintro q ⟨hm,hv⟩
    refine supporting_frontier (show ‖-vertical n‖ = 1 by rw [norm_neg,vertical_unit])
      ⟨hm,fun y hy => ?_⟩
    change ⟪q,vertical n⟫ = 0 at hv
    rw [inner_neg_right,inner_neg_right,neg_le_neg_iff,hv]
    exact ((mem_cutBody h).mp hy).2

theorem offset_cut_surface (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (ht : 0 < t) :
    CapillarySurface θ (capillaryOffset θ ν t '' Γ) (cutBody h t) (offsetNormal K ν θ t) where
  compact := h.compact.image_of_continuousOn (offset_cont h t)
  connected := h.connected.image _ (offset_cont h t)
  contact := by
    obtain ⟨q,hq,hh⟩ := h.contact
    exact ⟨_,mem_image_of_mem _ hq,(offset_ground h ht.le hq).mpr hh⟩
  interior := h.interior.mono (interior_mono (subset_cutBody h t))
  upper := fun _ hy => ((mem_cutBody h).mp hy).2
  boundary := cut_body_boundary h hθ ht
  unit := by
    rintro _ ⟨q,hq,rfl⟩
    rw [offset_normal h ht.le hq,h.unit _ hq]
  outward := by
    rintro _ ⟨q,hq,rfl⟩
    rw [offset_normal h ht.le hq]
    exact offset_cut_support h ht.le hq
  angle := by
    rintro _ ⟨⟨q,hq,rfl⟩,hh⟩
    rw [offset_normal h ht.le hq]
    exact h.angle _ ⟨hq,(offset_ground h ht.le hq).mp hh⟩
  charts := by
    rintro _ ⟨q,hq,rfl⟩
    exact offset_chart h hθ ht.le hq

theorem offset_inverse (_hn : 0 < n) (h : CapillarySurface θ Γ K ν)
    (hθ : Angle θ) (ht : 0 < t) (hq : q ∈ unitCap n θ) :
    inverseNormal θ (capillaryOffset θ ν t '' Γ) (offsetNormal K ν θ t) q =
      inverseNormal θ Γ ν q + t • q := by
  obtain ⟨hp,he⟩ := inverse_right h hθ hq
  have hi := inverse_left (offset_cut_surface h hθ ht) hθ (mem_image_of_mem _ hp)
  rw [translatedNormal,offset_normal h ht.le hp,← translatedNormal,he,capillaryOffset,he] at hi
  exact hi

theorem offset_support_add (hn : 0 < n) (h : CapillarySurface θ Γ K ν)
    (hθ : Angle θ) (ht : 0 < t) (hq : q ∈ unitCap n θ) :
    capSupport θ (capillaryOffset θ ν t '' Γ) (offsetNormal K ν θ t) q =
      capSupport θ Γ ν q + t * weight θ q := by
  rw [capSupport,offset_inverse hn h hθ ht hq,inner_add_left,real_inner_smul_left,
    weight_inner hq,capSupport]

/-- The support value in each cap direction, with a point of contact on the
ground for directions on the rim. -/
def HasCapSupport (A : Solid (n+1)) (θ : ℝ) (s : E (n+1) → ℝ) : Prop :=
  ∀ q ∈ unitCap n θ, (∀ y ∈ A, ⟪y,translate θ q⟫ ≤ s q) ∧
    ∃ z ∈ A, ⟪z,translate θ q⟫ = s q ∧
      (⟪translate θ q,vertical n⟫ = Real.cos θ → z ∈ ground n)

theorem surface_hasCapSupport (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) :
    HasCapSupport K θ (capSupport θ Γ ν) := by
  intro q hq
  have hx := (inverse_right h hθ hq).1
  refine ⟨fun _ hy => (support_max h hθ hq).2.2 (mem_image_of_mem _ hy),
    _,h.mem hx,rfl,fun he => ?_⟩
  apply (floor_iff h hθ hx).mpr
  rw [normal_inverse h hθ hq]
  exact he

/-- The support functions determine the body in the upper half-space. -/
theorem eq_of_cap_support {A B : Solid (n+1)} {f g : E (n+1) → ℝ}
    (hθ : Angle θ) (ha : (A : Set (E (n+1))) ⊆ upperHalf n)
    (hb : (B : Set (E (n+1))) ⊆ upperHalf n)
    (ga : ∃ z ∈ A, z ∈ ground n) (gb : ∃ z ∈ B, z ∈ ground n)
    (hf : HasCapSupport A θ f) (hg : HasCapSupport B θ g) (he : EqOn f g (unitCap n θ)) :
    A = B := by
  have incl {U V : Solid (n+1)} {u v : E (n+1) → ℝ}
      (hu : (U : Set (E (n+1))) ⊆ upperHalf n) (hv : ∃ z ∈ V, z ∈ ground n)
      (hs : HasCapSupport U θ u) (hs' : HasCapSupport V θ v)
      (heq : EqOn u v (unitCap n θ)) : (U : Set (E (n+1))) ⊆ V := by
    intro y hy
    refine mem_of_cap_support hθ (hu hy) hv ?_
    intro d hd
    obtain ⟨q,hq,rfl⟩ := (translated_bijective n θ).surjOn hd
    obtain ⟨z,hz,hval,hrim⟩ := (hs' q hq).2
    exact ⟨z,hz,((hs q hq).1 y hy).trans_eq ((heq hq).trans hval.symm),hrim⟩
  exact ConvexBody.ext (Subset.antisymm (incl ha gb hf hg he) (incl hb ga hg hf he.symm))

/-- The support function of the Minkowski sum, as in [MWWX25, Proposition 2.8]. -/
theorem enlarged_support_add (hn : 0 < n) (h : CapillarySurface θ Γ K ν)
    (hθ : Angle θ) (ht : 0 < t) :
    HasCapSupport (enlarged K θ t) θ (fun q => capSupport θ Γ ν q + t * weight θ q) := by
  intro q hq
  obtain ⟨h₁,x,hx,hx',hx₀⟩ := surface_hasCapSupport h hθ q hq
  obtain ⟨h₂,y,hy,hy',hy₀⟩ := surface_hasCapSupport (unit_surface hn hθ) hθ q hq
  dsimp only
  rw [← model_support hn hθ hq]
  constructor
  · intro z hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_enlarged.mp hz
    rw [inner_add_left,real_inner_smul_left]
    exact add_le_add (h₁ _ ha) (mul_le_mul_of_nonneg_left (h₂ _ hb) ht.le)
  · refine ⟨x + t • y,mem_enlarged.mpr ⟨x,hx,y,hy,rfl⟩,?_,?_⟩
    · rw [inner_add_left,real_inner_smul_left,hx',hy']
    · intro he
      change ⟪x + t • y,vertical n⟫ = 0
      rw [inner_add_left,real_inner_smul_left,show ⟪x,vertical n⟫ = 0 from hx₀ he,
        show ⟪y,vertical n⟫ = 0 from hy₀ he,mul_zero,add_zero]

/-- Step 7. Both bodies have capillary support function s + tℓ. -/
theorem cutBody_eq_enlarged (hn : 0 < n) (h : CapillarySurface θ Γ K ν)
    (hθ : Angle θ) (ht : 0 < t) : cutBody h t = enlarged K θ t := by
  have hs := offset_cut_surface h hθ ht
  obtain ⟨x,hx,hx₀⟩ := h.contact
  exact eq_of_cap_support hθ hs.upper (enlarged_upper h ht.le)
    ⟨x,subset_cutBody h t (h.mem hx),hx₀⟩ ⟨x,enlarged_subset K θ t (h.mem hx),hx₀⟩
    (surface_hasCapSupport hs hθ) (enlarged_support_add hn h hθ ht)
    (fun _ hq => offset_support_add hn h hθ ht hq)

theorem cut (hn : 0 < n) (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (ht : 0 < t) :
    (enlarged K θ t : Set (E (n+1))) = shiftedParallel K θ t ∩ upperHalf n := by
  rw [← cutBody_eq_enlarged hn h hθ ht]
  rfl

theorem offset_surface (hn : 0 < n) (h : CapillarySurface θ Γ K ν) (hθ : Angle θ)
    (ht : 0 < t) :
    CapillarySurface θ (capillaryOffset θ ν t '' Γ) (enlarged K θ t) (offsetNormal K ν θ t) := by
  rw [← cutBody_eq_enlarged hn h hθ ht]
  exact offset_cut_surface h hθ ht

theorem boundary (hn : 0 < n) (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (ht : 0 < t) :
    frontier (enlarged K θ t : Set (E (n+1))) =
      capillaryOffset θ ν t '' Γ ∪ ((enlarged K θ t : Set (E (n+1))) ∩ ground n) :=
  (offset_surface hn h hθ ht).boundary

/-- Theorem 2.4 for all contact angles in (0, π), pp. 5–7. -/
theorem theorem_2_4 (hn : 0 < n) (h₀ : 0 < θ) (hπ : θ < Real.pi)
    (h : CapillarySurface θ Γ K ν) (ht : 0 < t) :
    CapillarySurface θ (capillaryOffset θ ν t '' Γ) (K + t • cutBall n θ)
        (offsetNormal K ν θ t) ∧
      (↑(K + t • cutBall n θ) : Set (E (n+1))) = shiftedParallel K θ t ∩ upperHalf n ∧
      InjOn (capillaryOffset θ ν t) Γ ∧
      ∀ q ∈ Γ, offsetNormal K ν θ t (capillaryOffset θ ν t q) = ν q :=
  ⟨offset_surface hn h ⟨h₀,hπ⟩ ht,cut hn h ⟨h₀,hπ⟩ ht,
    offset_injective_of_angle h ⟨h₀,hπ⟩ ht,
    fun _ hq => offset_normal h ht.le hq⟩


end Wide

end CapillaryLp

