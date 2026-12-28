import CapillaryLp.Hessian

/-! # Smooth homogeneous functions of integral degree -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

namespace PolynomialData

variable {m d j : ℕ} {a b : E n}

def hom (n d : ℕ) : Submodule ℝ (E n → ℝ) where
  carrier := {u | ContDiff ℝ ∞ u ∧ ∀ (t : ℝ) (x : E n), u (t • x) = t^d * u x}
  zero_mem' := ⟨contDiff_const,by simp⟩
  add_mem' := by
    rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨hu.add hv,fun t x => by simp [hu',hv',mul_add]⟩
  smul_mem' := by
    rintro t u ⟨hu,hu'⟩
    exact ⟨contDiff_const.smul hu,fun s x => by simp [hu']; ring⟩

theorem hom_scale (hu : u ∈ hom n d) (t : ℝ) (x : E n) : u (t • x) = t^d * u x := hu.2 t x

theorem hom_smooth (hu : u ∈ hom n d) : ContDiff ℝ ∞ u := hu.1

theorem hom_diff (hu : u ∈ hom n d) (x : E n) : DifferentiableAt ℝ u x :=
  (hom_smooth hu).differentiable (by simp) _

theorem hom_const (hu : u ∈ hom n 0) : u = fun _ => u 0 := by
  funext x
  simpa using (hom_scale hu 0 x).symm

theorem hom_mul (hu : u ∈ hom n d) (hv : v ∈ hom n j) : u*v ∈ hom n (d+j) := by
  refine ⟨(hom_smooth hu).mul (hom_smooth hv),fun t x => ?_⟩
  simp only [Pi.mul_apply,hom_scale hu,hom_scale hv,pow_add]
  ring

theorem euler (hu : u ∈ hom n d) (x : E n) : fderiv ℝ u x x = (d:ℝ) * u x := by
  have he : (fun t : ℝ => u (t • x)) = fun t => t^d * u x :=
    funext fun _ => hom_scale hu _ x
  have h1 := (hom_diff hu ((1:ℝ) • x)).hasFDerivAt.comp_hasDerivAt (1:ℝ)
    ((hasDerivAt_id' (1:ℝ)).smul_const x)
  have h2 := ((hasDerivAt_id' (1:ℝ)).pow d).mul_const (u x)
  have h3 : HasDerivAt (fun t : ℝ => u (t • x)) (fderiv ℝ u ((1:ℝ) • x) ((1:ℝ) • x)) 1 := h1
  rw [he] at h3
  simpa using h3.unique h2

def partialD (a : E n) (u : E n → ℝ) (x : E n) := fderiv ℝ u x a

theorem hom_partial (hu : u ∈ hom n (d+1)) (a : E n) : partialD a u ∈ hom n d := by
  have hc : ContDiff ℝ ∞ (fderiv ℝ u) := (hom_smooth hu).fderiv_right (by simp)
  refine ⟨hc.clm_apply contDiff_const,?_⟩
  intro t x
  have hp (s : ℝ) (hs : s ≠ 0) : partialD a u (s • x) = s^d * partialD a u x := by
    have h : (fun z => u (s • z)) = fun z => s^(d+1) * u z :=
      funext fun _ => hom_scale hu _ _
    have hl := (hom_diff hu (s • x)).hasFDerivAt.comp x ((hasFDerivAt_id x).const_smul s)
    have hr := (hom_diff hu x).hasFDerivAt.const_smul (s^(d+1))
    have he := congrArg (fun L : E n →L[ℝ] ℝ => L a) (hl.unique (hr.congr_of_eventuallyEq
      (Eventually.of_forall (fun z => congrFun h z))))
    simp at he
    unfold partialD
    apply mul_left_cancel₀ hs
    rw [he,pow_succ]
    ring
  have hl : Continuous (fun t : ℝ => partialD a u (t • x)) :=
    (hc.continuous.clm_apply continuous_const).comp (continuous_id.smul continuous_const)
  have hr : Continuous (fun t : ℝ => t^d * partialD a u x) :=
    (continuous_id.pow _).mul continuous_const
  exact tendsto_nhds_unique_of_eventuallyEq (hl.continuousWithinAt (s := {t}ᶜ))
    (hr.continuousWithinAt (s := {t}ᶜ)) (by
      by_cases ht : t = 0
      · subst t
        exact (eventually_mem_nhdsWithin).mono fun s hs => hp s hs
      · exact ((eventually_ne_nhds ht).filter_mono nhdsWithin_le_nhds).mono hp)

end PolynomialData


end CapillaryLp

