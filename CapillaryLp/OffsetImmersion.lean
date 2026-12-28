import CapillaryLp.WideTransverse
import CapillaryLp.PatchForms
import Mathlib.Analysis.InnerProductSpace.Spectrum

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

theorem chart_second_symm (h : CapillarySurface θ Γ K ν) (hθ : Angle θ) (hq : q ∈ Γ)
    (C : SurfaceChart Γ ν q) (a b : E n) :
    ⟪fderiv ℝ C.X C.center a, fderiv ℝ C.N C.center b⟫ =
      ⟪fderiv ℝ C.X C.center b, fderiv ℝ C.N C.center a⟫ := by
  obtain ⟨Y,hY⟩ := parametrization h hθ
  obtain ⟨x,hx,rfl⟩ := hY.surface.surjOn hq
  obtain ⟨B,hB⟩ := hY.transition hx C
  obtain ⟨a,rfl⟩ := B.surjective a
  obtain ⟨b,rfl⟩ := B.surjective b
  rw [(hB a).1,(hB b).2,(hB b).1,(hB a).2]
  exact hY.second_symm hx a b

/-- Step 2 of Theorem 2.4. The differential acts by 1 + t κᵢ in each principal direction. -/
theorem chart_offset_inj_principal (h : CapillarySurface θ Γ K ν)
    (hθ : Angle θ) (hq : q ∈ Γ) (C : SurfaceChart Γ ν q) (ht : 0 ≤ t) :
    Function.Injective (fderiv ℝ (chartOffset C θ t) C.center) := by
  let X := (fderiv ℝ C.X C.center).toLinearMap
  let N := (fderiv ℝ C.N C.center).toLinearMap
  let V := LinearMap.range X
  let B : E n ≃ₗ[ℝ] V := LinearEquiv.ofInjective X C.inj_X
  have hn (a : E n) : N a ∈ V :=
    tangent_range (h.unit _ hq) C.inj_X C.tangent (C.tangentN a)
  let A : V →ₗ[ℝ] V := (N.codRestrict V hn).comp B.symm.toLinearMap
  have hA (a : E n) : (A (B a) : E (n+1)) = N a := by
    change N (B.symm (B a)) = N a
    rw [B.symm_apply_apply]
  have hs : A.IsSymmetric := by
    intro v w
    obtain ⟨a,rfl⟩ := B.surjective v
    obtain ⟨b,rfl⟩ := B.surjective w
    change ⟪(A (B a) : E (n+1)), (B b : E (n+1))⟫ =
      ⟪(B a : E (n+1)), (A (B b) : E (n+1))⟫
    rw [hA,hA,real_inner_comm]
    exact chart_second_symm h hθ hq C b a
  have hpos (v : V) (hv : v ≠ 0) : 0 < ⟪v,A v⟫ := by
    obtain ⟨a,rfl⟩ := B.surjective v
    change 0 < ⟪(B a : E (n+1)),(A (B a) : E (n+1))⟫
    rw [hA]
    exact C.second a (fun ha => hv (by rw [ha,map_zero]))
  have hd : Module.finrank ℝ V = n := by
    rw [← B.finrank_eq,finrank_euclideanSpace_fin]
  let e := hs.eigenvectorBasis hd
  have hκ (i : Fin n) : 0 < hs.eigenvalues hd i := by
    have hu := e.norm_eq_one i
    have h₀ := hpos (e i) (norm_ne_zero_iff.mp (by rw [hu]; norm_num))
    have hei : A (e i) = hs.eigenvalues hd i • e i := hs.apply_eigenvectorBasis hd i
    rw [hei] at h₀
    change 0 < ⟪(e i : E (n+1)),hs.eigenvalues hd i • (e i : E (n+1))⟫ at h₀
    change ‖(e i : E (n+1))‖ = 1 at hu
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one] at h₀
    exact h₀
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  rw [chart_offset_deriv] at ha
  have hzero : B a + t • A (B a) = 0 := by
    apply Subtype.ext
    change (B a : E (n+1)) + t • (A (B a) : E (n+1)) = 0
    rw [hA]
    exact ha
  apply B.injective
  rw [map_zero]
  apply e.repr.injective
  ext i
  have hdφ : (1 + t * hs.eigenvalues hd i) * e.repr (B a) i = 0 := by
    have hz := congrArg (fun v => e.repr v i) hzero
    have hev : e.repr (A (B a)) i = hs.eigenvalues hd i * e.repr (B a) i :=
      hs.eigenvectorBasis_apply_self_apply hd (B a) i
    simp only [map_add,map_smul,map_zero,PiLp.add_apply,PiLp.smul_apply,PiLp.zero_apply,
      smul_eq_mul,hev] at hz
    rwa [add_mul,one_mul,mul_assoc]
  have hp := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg ht (hκ i).le)
  rw [map_zero,PiLp.zero_apply]
  exact (mul_eq_zero.mp hdφ).resolve_left hp.ne'

/-- At the image of a point with supporting unit normal, transport its normal
by the inverse of the offset map. -/
def offsetNormal (K : Solid (n+1)) (ν : E (n+1) → E (n+1)) (θ t : ℝ) :=
  ν ∘ Function.invFunOn (capillaryOffset θ ν t) (normalLocus K ν)

theorem offset_normal (h : CapillarySurface θ Γ K ν) (ht : 0 ≤ t) (hq : q ∈ Γ) :
    offsetNormal K ν θ t (capillaryOffset θ ν t q) = ν q :=
  congrArg ν ((offset_injective_on_locus K ν θ ht).leftInvOn_invFunOn
    (subset_normalLocus h hq))

theorem chart_offset_right (h : CapillarySurface θ Γ K ν) (ht : 0 ≤ t) (hq : q ∈ Γ)
    (C : SurfaceChart Γ ν q) {B : E (n+1) → E n}
    (hb : ∀ᶠ z in 𝓝 C.center, B (chartOffset C θ t z) = z) :
    ∀ᶠ y in 𝓝[capillaryOffset θ ν t '' Γ] (capillaryOffset θ ν t q),
      chartOffset C θ t (B y) = y ∧ C.N (B y) = offsetNormal K ν θ t y := by
  have hy := C.smoothY.continuousAt.continuousWithinAt (s:=Γ) |>.tendsto
  rw [C.coord] at hy
  have he : ∀ᶠ z in 𝓝[Γ] q,
      chartOffset C θ t (B (capillaryOffset θ ν t z)) = capillaryOffset θ ν t z ∧
        C.N (B (capillaryOffset θ ν t z)) = offsetNormal K ν θ t (capillaryOffset θ ν t z) := by
    filter_upwards [C.right,hy.eventually hb,self_mem_nhdsWithin] with z hC hg hz
    have hx : chartOffset C θ t (C.Y z) = capillaryOffset θ ν t z := by
      rw [chartOffset,hC.1,hC.2]; rfl
    rw [hx] at hg
    rw [hg,hx,hC.2,offset_normal h ht hz]
    exact ⟨rfl,rfl⟩
  -- The continuous injection of the compact surface is an embedding.
  rw [eventually_nhdsWithin_iff] at he
  obtain ⟨U,hU,ho,hqU⟩ := _root_.mem_nhds_iff.mp he
  have hc : ContinuousOn (capillaryOffset θ ν t) Γ :=
    continuousOn_id.add ((h.normal_cont.sub continuousOn_const).const_smul t)
  have hc' := (h.compact.diff ho).image_of_continuousOn (hc.mono sdiff_subset)
  have hn : capillaryOffset θ ν t q ∉ capillaryOffset θ ν t '' (Γ \ U) := by
    rintro ⟨z,hz,hz'⟩
    exact hz.2 ((offset_injective h ht hz.1 hq hz').symm ▸ hqU)
  filter_upwards [(hc'.isClosed.isOpen_compl.eventually_mem hn).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hy' hm
  obtain ⟨z,hz,rfl⟩ := hm
  have hzU : z ∈ U := by
    by_contra hz'
    exact hy' ⟨z,⟨hz,hz'⟩,rfl⟩
  exact hU hzU hz

end Wide

end CapillaryLp

