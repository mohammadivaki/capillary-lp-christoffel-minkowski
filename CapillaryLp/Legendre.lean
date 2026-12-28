import CapillaryLp.ConvexPotential

/-! # Legendre duality through the boundary of the gradient image -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

def legendre (f : E n → ℝ) (G : E n → E n) (y : E n) := ⟪G y,y⟫ - f (G y)

theorem grad_legendre (hf : DifferentiableAt ℝ f (G y)) (hg : DifferentiableAt ℝ G y)
    (he : gradient f (G y) = y) : gradient (legendre f G) y = G y := by
  apply ext_inner_right ℝ
  intro a
  have hi : DifferentiableAt ℝ (fun z : E n => z) y := differentiableAt_id
  rw [inner_gradient_left]
  change fderiv ℝ (fun z => ⟪G z,z⟫ - (f ∘ G) z) y a = _
  rw [fderiv_fun_sub (hg.inner ℝ hi) (hf.comp y hg)]
  change fderiv ℝ (fun z => ⟪G z,z⟫) y a - fderiv ℝ (f ∘ G) y a = _
  rw [fderiv_inner_apply ℝ hg hi,fderiv_comp _ hf hg,ContinuousLinearMap.comp_apply,
    ← inner_gradient_left,he,real_inner_comm _ y]
  simp

namespace SmoothInverse

theorem legendre_smooth (h : SmoothInverse Ω (gradient f) G) (hf : Potential Ω f)
    (hx : x ∈ Ω) : ContDiffAt ℝ ∞ (legendre f G) (gradient f x) := by
  have hh : ContDiffAt ℝ ∞ f (G (gradient f x)) := by rw [h.apply hx]; exact hf.smooth _ hx
  exact ((h.inverse _ hx).inner ℝ contDiffAt_id).sub (hh.comp _ (h.inverse _ hx))

theorem grad_eq_near (h : SmoothInverse Ω (gradient f) G) (hf : Potential Ω f) (hx : x ∈ Ω) :
    gradient (legendre f G) =ᶠ[𝓝 (gradient f x)] G := by
  have hd := (hf.cd2 hx).eventually (by simp)
  have he := ((h.inverse _ hx).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by simp)
  filter_upwards [(h.inverse_cont hx).eventually hd,he,h.right _ hx] with y hy hg hh
  exact grad_legendre (hy.differentiableAt (by simp)) (hg.differentiableAt (by simp)) hh

theorem grad_eq (h : SmoothInverse Ω (gradient f) G) (hf : Potential Ω f) (hx : x ∈ Ω) :
    gradient (legendre f G) (gradient f x) = x :=
  (h.grad_eq_near hf hx).self_of_nhds.trans (h.apply hx)

theorem legendre_value (h : SmoothInverse Ω (gradient f) G) (hx : x ∈ Ω) :
    legendre f G (gradient f x) = -height f x := by
  rw [legendre,h.apply hx,height,← inner_gradient_left,real_inner_comm x,neg_sub]

theorem legendre_height (h : SmoothInverse Ω (gradient f) G) (hf : Potential Ω f) (hx : x ∈ Ω) :
    height (legendre f G) (gradient f x) = -f x := by
  rw [height,← inner_gradient_left,h.grad_eq hf hx,legendre,h.apply hx]
  ring

theorem inverse_deriv (h : SmoothInverse Ω F G) (hx : x ∈ Ω) (a : E n) :
    fderiv ℝ F x (fderiv ℝ G (F x) a) = a := by
  have he : F ∘ G =ᶠ[𝓝 (F x)] id := h.right _ hx
  have hd := he.fderiv_eq (𝕜:=ℝ)
  have hd' : DifferentiableAt ℝ F (G (F x)) := by
    rw [h.apply hx]
    exact (h.smooth _ hx).differentiableAt (by simp)
  rw [fderiv_comp _ hd' ((h.inverse _ hx).differentiableAt (by simp)),h.apply hx,fderiv_id] at hd
  exact DFunLike.congr_fun hd a

theorem legendre_pos (h : SmoothInverse Ω (gradient f) G) (hf : Potential Ω f) (hx : x ∈ Ω)
    {a : E n} (ha : a ≠ 0) : 0 < D2 (legendre f G) (gradient f x) a a := by
  let b := fderiv ℝ G (gradient f x) a
  have he : fderiv ℝ (gradient f) x b = a := h.inverse_deriv hx a
  have hb : b ≠ 0 := by
    intro hz
    rw [hz,map_zero] at he
    exact ha he.symm
  have hh := hf.pos _ hx b hb
  rw [← grad_pair (hf.cd2 hx),he,real_inner_comm] at hh
  rw [← grad_pair ((h.legendre_smooth hf hx).of_le (by simp)),(h.grad_eq_near hf hx).fderiv_eq]
  exact hh

theorem legendre_potential (h : SmoothInverse Ω (gradient f) G) (hf : Potential Ω f)
    (hc : Convex ℝ (gradient f '' Ω)) : Potential (gradient f '' Ω) (legendre f G) := by
  refine ⟨hf.image_compact,hc,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact h.legendre_smooth hf hx
  · rintro _ ⟨x,hx,rfl⟩ a ha
    exact h.legendre_pos hf hx ha

end SmoothInverse

end CapillaryLp

