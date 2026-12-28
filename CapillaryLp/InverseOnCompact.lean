import CapillaryLp.Surface
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! # Smooth inversion on a neighborhood of a compact set -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {n : ℕ} {R : ℝ} {u v : E n → ℝ} {x y : E n}

variable {S T Ω : Set (E n)} {F G : E n → E n} {f g : E n → ℝ} {θ : ℝ} {k : ℕ}

structure SmoothInverse (S : Set (E n)) (F G : E n → E n) : Prop where
  smooth : ∀ x ∈ S, ContDiffAt ℝ ∞ F x
  inverse : ∀ x ∈ S, ContDiffAt ℝ ∞ G (F x)
  left : ∀ x ∈ S, ∀ᶠ z in 𝓝 x, G (F z) = z
  right : ∀ x ∈ S, ∀ᶠ z in 𝓝 (F x), F (G z) = z

theorem smooth_inverse_local (hc : ContDiffAt ℝ ∞ F x)
    (hi : Function.Injective (fderiv ℝ F x)) :
    ∃ G, ContDiffAt ℝ ∞ G (F x) ∧ (∀ᶠ z in 𝓝 x, G (F z) = z) ∧
      ∀ᶠ z in 𝓝 (F x), F (G z) = z := by
  have hs : Function.Surjective (fderiv ℝ F x).toLinearMap :=
    LinearMap.injective_iff_surjective.mp hi
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ F x)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  have hd : HasFDerivAt F (L : E n →L[ℝ] E n) x :=
    (hc.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h := hc.hasStrictFDerivAt hd hn
  exact ⟨hc.localInverse hd hn,hc.to_localInverse hd hn,h.eventually_left_inverse,
    h.eventually_right_inverse⟩

theorem smooth_inverse_compact (hs : IsCompact S) (hc : ∀ x ∈ S, ContDiffAt ℝ ∞ F x)
    (hi : ∀ x ∈ S, Function.Injective (fderiv ℝ F x)) (h : InjOn F S) :
    ∃ G, SmoothInverse S F G := by
  have hl (x) (hx : x ∈ S) : ∃ U ∈ 𝓝 x, InjOn F U := by
    obtain ⟨G,_,he,_⟩ := smooth_inverse_local (hc _ hx) (hi _ hx)
    exact ⟨{z | G (F z) = z},he,(show LeftInvOn G F {z | G (F z) = z} from fun _ hz => hz).injOn⟩
  obtain ⟨U,ho,hu,hinj⟩ := h.exists_isOpen_superset hs (fun _ hx => (hc _ hx).continuousAt) hl
  let G := Function.invFunOn F U
  have he (x) (hx : x ∈ S) :
      ContDiffAt ℝ ∞ G (F x) ∧ ∀ᶠ z in 𝓝 (F x), F (G z) = z := by
    obtain ⟨g,hg,h₁,h₂⟩ := smooth_inverse_local (hc _ hx) (hi _ hx)
    have ht := hg.continuousAt.tendsto
    rw [h₁.self_of_nhds] at ht
    have hh : G =ᶠ[𝓝 (F x)] g := by
      filter_upwards [ht.eventually_mem (ho.mem_nhds (hu hx)),h₂] with z hz hz'
      exact (congrArg G hz'.symm).trans (hinj.leftInvOn_invFunOn hz)
    exact ⟨hg.congr_of_eventuallyEq hh, (hh.fun_comp F).trans h₂⟩
  refine ⟨G,hc,fun _ hx => (he _ hx).1,?_,fun _ hx => (he _ hx).2⟩
  intro x hx
  filter_upwards [ho.mem_nhds (hu hx)] with z hz
  exact hinj.leftInvOn_invFunOn hz

namespace SmoothInverse

theorem apply (h : SmoothInverse S F G) (hx : x ∈ S) : G (F x) = x :=
  (h.left _ hx).self_of_nhds

theorem inverse_cont (h : SmoothInverse S F G) (hx : x ∈ S) :
    Tendsto G (𝓝 (F x)) (𝓝 x) := by
  simpa only [h.apply hx] using (h.inverse _ hx).continuousAt.tendsto

theorem interior_iff (h : SmoothInverse S F G) (hx : x ∈ S) :
    F x ∈ interior (F '' S) ↔ x ∈ interior S := by
  rw [mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds]
  constructor
  · intro hm
    filter_upwards [(h.smooth _ hx).continuousAt.tendsto.eventually_mem hm,
      h.left _ hx] with z hz he
    obtain ⟨y,hy,hy'⟩ := hz
    rwa [← he,← hy',h.apply hy]
  · intro hm
    filter_upwards [(h.inverse_cont hx).eventually_mem hm,h.right _ hx] with z hz he
    exact ⟨_,hz,he⟩

theorem frontier_iff (h : SmoothInverse S F G) (hx : x ∈ S) :
    F x ∈ frontier (F '' S) ↔ x ∈ frontier S := by
  rw [frontier,frontier,Set.mem_sdiff,Set.mem_sdiff,h.interior_iff hx,
    and_iff_right (subset_closure hx),and_iff_right (subset_closure (mem_image_of_mem F hx))]

end SmoothInverse

end CapillaryLp

