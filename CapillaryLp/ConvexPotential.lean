import CapillaryLp.InverseOnCompact

/-! # Smooth convex functions with positive Hessian on a compact domain -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

structure Potential (Ω : Set (E n)) (f : E n → ℝ) : Prop where
  compact : IsCompact Ω
  convex : Convex ℝ Ω
  smooth : ∀ x ∈ Ω, ContDiffAt ℝ ∞ f x
  pos : ∀ x ∈ Ω, ∀ h : E n, h ≠ 0 → 0 < D2 f x h h

theorem Cap.potential (hu : Cap R u) (hs : Smooth R u) : Potential (disk n R) u :=
  ⟨disk_compact n R,disk_convex n R,hs,hu.pos⟩

namespace Potential

theorem cd2 (h : Potential Ω f) (hx : x ∈ Ω) : ContDiffAt ℝ 2 f x :=
  (h.smooth _ hx).of_le (by simp)

theorem diff (h : Potential Ω f) (hx : x ∈ Ω) : DifferentiableAt ℝ f x :=
  (h.smooth _ hx).differentiableAt (by simp)

theorem grad_smooth (h : Potential Ω f) (hx : x ∈ Ω) : ContDiffAt ℝ ∞ (gradient f) x := by
  let L : (E n →L[ℝ] ℝ) ≃ₗᵢ[ℝ] E n := (InnerProductSpace.toDual ℝ _).symm
  exact L.contDiff.contDiffAt.comp x ((h.smooth _ hx).fderiv_right (m:=∞) (by simp))

theorem image_compact (h : Potential Ω f) : IsCompact (gradient f '' Ω) :=
  h.compact.image_of_continuousOn (fun _ hx => (h.grad_smooth hx).continuousAt.continuousWithinAt)

theorem tangent (h : Potential Ω f) (hx : x ∈ Ω) (hy : y ∈ Ω) (hne : x ≠ y) :
    f x + ⟪gradient f x,y-x⟫ < f y := by
  let a := y-x
  let L (s : ℝ) := f (x + s • a)
  let D (s : ℝ) := fderiv ℝ f (x + s • a) a
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := h.convex.add_smul_sub_mem hx hy ht
  have hd (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt L (D t) t :=
    along_deriv (h.diff (ha t ht))
  have he (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivAt D (D2 f (x+t • a) a a) t :=
    along_D_deriv (((h.cd2 (ha t ht)).fderiv_right (m:=1)
      (by norm_num)).differentiableAt one_ne_zero)
  have hm : StrictMonoOn D (Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun t ht => (he t ht).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [(he t (interior_subset ht)).deriv]
    exact h.pos _ (ha _ (interior_subset ht)) _ (sub_ne_zero.mpr hne.symm)
  obtain ⟨t,ht,heq⟩ := exists_hasDerivAt_eq_slope L D zero_lt_one
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  have hh := (hm (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self ht) ht.1).trans_eq heq
  rw [inner_gradient_left]
  simp [L,D,a] at hh
  rw [map_sub]
  linarith

theorem support_le (h : Potential Ω f) (hx : x ∈ Ω) (hy : y ∈ Ω) :
    f x + ⟪gradient f x,y-x⟫ ≤ f y := by
  rcases eq_or_ne x y with rfl|hne
  · simp
  exact (h.tangent hx hy hne).le

theorem convexOn (h : Potential Ω f) : ConvexOn ℝ Ω f := by
  refine ⟨h.convex,?_⟩
  intro x hx y hy a b ha hb he
  let z := a • x + b • y
  have hz : z ∈ Ω := h.convex hx hy ha hb he
  have hh : a * ⟪gradient f z,x-z⟫ + b * ⟪gradient f z,y-z⟫ = 0 := by
    rw [← real_inner_smul_right,← real_inner_smul_right,← inner_add_right,smul_sub,smul_sub,
      sub_add_sub_comm,← add_smul,he,one_smul,show a • x + b • y = z from rfl,sub_self,inner_zero_right]
  change f z ≤ a * f x + b * f y
  linarith only [mul_le_mul_of_nonneg_left (h.support_le hz hx) ha,
    mul_le_mul_of_nonneg_left (h.support_le hz hy) hb,hh,congrArg (· * f z) he]

theorem grad_inj (h : Potential Ω f) : InjOn (gradient f) Ω := by
  intro x hx y hy he
  by_contra hn
  have hi := h.tangent hx hy hn
  have hj := h.tangent hy hx (Ne.symm hn)
  rw [he,← neg_sub,inner_neg_right] at hi
  linarith

theorem grad_regular (h : Potential Ω f) (hx : x ∈ Ω) :
    Function.Injective (fderiv ℝ (gradient f) x) := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro a ha
  by_contra hn
  have hp := h.pos _ hx a hn
  rw [← grad_pair (h.cd2 hx),ha,inner_zero_left] at hp
  exact lt_irrefl _ hp

theorem inverse (h : Potential Ω f) : ∃ G, SmoothInverse Ω (gradient f) G :=
  smooth_inverse_compact h.compact (fun _ hx => h.grad_smooth hx)
    (fun _ hx => h.grad_regular hx) h.grad_inj

end Potential

end CapillaryLp

