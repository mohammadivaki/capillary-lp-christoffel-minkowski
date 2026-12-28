import CapillaryLp.RegularCapillary
import CapillaryLp.ConvexSlope

/-! # The angle of a graph at the boundary of a convex body -/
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


def reflectedPoint (f : E n → ℝ) (x : E n) := -ambient n (x,f x)

theorem graph_reflected :
    -Γ = (fun x => ambient n (x,f x)) '' Ω ↔ Γ = reflectedPoint f '' Ω := by
  rw [neg_eq_iff_eq_neg,← Set.image_neg_eq_neg,Set.image_image]
  rfl

theorem reflected_height (f : E n → ℝ) (x : E n) :
    ⟪reflectedPoint f x,vertical n⟫ = -f x := by
  rw [reflectedPoint,inner_neg_left,vertical_component]

theorem reflected_deriv (h : DifferentiableWithinAt ℝ f Ω x) :
    HasFDerivWithinAt (reflectedPoint f)
      (-((ambient n).toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ (E n)).prod (fderivWithin ℝ f Ω x)))) Ω x :=
  ((ambient n).hasFDerivAt.comp_hasFDerivWithinAt x
    ((hasFDerivAt_id x).hasFDerivWithinAt.prodMk h.hasFDerivWithinAt)).neg

theorem boundary_slope (h : CapillaryHypersurface θ Γ ν) (hθ : Acute θ)
    (hc : Convex ℝ Ω) (hi : (interior Ω).Nonempty)
    (hd : DifferentiableWithinAt ℝ f Ω x) (hx : x ∈ Ω) (hf : f x = 0)
    (hg : Γ = reflectedPoint f '' Ω) :
    ‖gradientWithin f Ω x‖ = Real.tan θ := by
  have hm : MapsTo (reflectedPoint f) Ω Γ := fun _ hy => hg.symm ▸ mem_image_of_mem _ hy
  have ha := h.angle _ ⟨hm hx,by
    change ⟪reflectedPoint f x,vertical n⟫ = 0
    rw [reflected_height,hf,neg_zero]⟩
  have hn := h.unit _ (hm hx)
  obtain ⟨⟨a,t⟩,he⟩ := (ambient n).surjective (ν (reflectedPoint f x))
  rw [← he,vertical_component] at ha
  change t = Real.cos θ at ha
  subst t
  have hb : a = -(Real.cos θ) • gradientWithin f Ω x := by
    apply ext_inner_right ℝ
    intro b
    have hh := h.tangent hm hx (uniqueDiffOn_convex hc hi _ hx) (reflected_deriv hd) b
    change ⟪-ambient n (b,fderivWithin ℝ f Ω x b),ν (reflectedPoint f x)⟫ = 0 at hh
    rw [← he,inner_neg_left,ambient_inner,neg_eq_zero] at hh
    change ⟪b,a⟫ + fderivWithin ℝ f Ω x b * Real.cos θ = 0 at hh
    rw [real_inner_smul_left,inner_gradientWithin_left,real_inner_comm b a]
    linarith
  rw [← he,hb] at hn
  have hh := ambient_norm_sq (-(Real.cos θ) • gradientWithin f Ω x,Real.cos θ)
  rw [hn,one_pow] at hh
  simp only [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hθ.cos_pos] at hh
  rw [← sq_eq_sq₀ (norm_nonneg _) hθ.tan_pos.le,Real.tan_eq_sin_div_cos,div_pow,
    eq_div_iff (pow_ne_zero _ hθ.cos_pos.ne')]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem CapillaryHypersurface.graphSlope (h : CapillaryHypersurface θ Γ ν) (hθ : Acute θ)
    (hc : IsCompact Ω) (hi : (interior Ω).Nonempty)
    (hf : ConvexOn ℝ Ω f) (hd : DifferentiableOn ℝ f Ω)
    (hb : ∀ x ∈ frontier Ω, f x = 0) (hg : Γ = reflectedPoint f '' Ω) :
    GraphSlope (Real.tan θ) Ω f where
  compact := hc
  convex := hf
  diff := hd
  nonpos x hx := by
    have hp : reflectedPoint f x ∈ Γ := by rw [hg]; exact mem_image_of_mem _ hx
    have hu : 0 ≤ ⟪reflectedPoint f x,vertical n⟫ := h.upper hp
    rwa [reflected_height,neg_nonneg] at hu
  boundary := hb
  rim x hx := by
    have hm := hc.isClosed.frontier_subset hx
    exact boundary_slope h hθ hf.1 hi (hd _ hm) hm (hb _ hx) hg

theorem even_reflected (he : EvenSurface Γ) (hg : Γ = reflectedPoint f '' Ω) :
    ∀ x ∈ Ω, -x ∈ Ω ∧ f (-x) = f x := by
  intro x hx
  have hp : reflectedPoint f x ∈ Γ := by rw [hg]; exact mem_image_of_mem _ hx
  have hh := he hp
  rw [hg] at hh
  obtain ⟨y,hy,hy'⟩ := hh
  simp only [reflectedPoint,← map_neg,reflection_ambient] at hy'
  have hu := (ambient n).injective hy'
  simp [reflection] at hu
  obtain ⟨hy',hf⟩ := hu
  have hs : y = -x := neg_eq_iff_eq_neg.mp hy'
  exact hs ▸ ⟨hy,hf⟩


end CapillaryLp

