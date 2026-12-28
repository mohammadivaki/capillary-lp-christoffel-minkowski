import CapillaryLp.Composition
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The first two derivatives of a curve at zero -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

abbrev DD (f : F → G) (x : F) := fderiv ℝ (fderiv ℝ f) x

structure Jet (f : ℝ → F) (a b : F) : Prop where
  diff : ∀ᶠ t in 𝓝 (0:ℝ), DifferentiableAt ℝ f t
  first : HasDerivAt f a 0
  second : HasDerivAt (deriv f) b 0

namespace Jet

variable {f g : ℝ → F} {a b c d : F}

theorem of_derivs {l : ℝ → F} (h : ∀ᶠ t in 𝓝 (0:ℝ), HasDerivAt f (l t) t)
    (h0 : l 0 = a) (h1 : HasDerivAt l b 0) : Jet f a b :=
  ⟨h.mono fun _ ht => ht.differentiableAt, h0 ▸ h.self_of_nhds,
    h1.congr_of_eventuallyEq (h.mono fun _ ht => ht.deriv)⟩

theorem congr (hf : Jet f a b) (h : g =ᶠ[𝓝 0] f) : Jet g a b := by
  refine ⟨?_,hf.first.congr_of_eventuallyEq h,hf.second.congr_of_eventuallyEq h.deriv⟩
  filter_upwards [hf.diff,h.eventuallyEq_nhds] with t hd he
  exact hd.congr_of_eventuallyEq he

theorem unique (hf : Jet f a b) (hg : Jet f c d) : b = d := hf.second.unique hg.second

theorem const (a : F) : Jet (fun _ => a) 0 0 :=
  of_derivs (l := fun _ => 0) (Eventually.of_forall fun _ => hasDerivAt_const _ _) rfl
    (hasDerivAt_const _ _)

theorem id : Jet (fun t => t) 1 0 :=
  of_derivs (l := fun _ => 1) (Eventually.of_forall fun _ => hasDerivAt_id' _) rfl
    (hasDerivAt_const _ _)

theorem add (hf : Jet f a b) (hg : Jet g c d) : Jet (fun t => f t + g t) (a+c) (b+d) :=
  of_derivs (l := fun t => deriv f t + deriv g t)
    ((hf.diff.and hg.diff).mono fun _ ht => ht.1.hasDerivAt.add ht.2.hasDerivAt)
    (by rw [hf.first.deriv,hg.first.deriv]) (hf.second.add hg.second)

theorem sub (hf : Jet f a b) (hg : Jet g c d) : Jet (fun t => f t - g t) (a-c) (b-d) :=
  of_derivs (l := fun t => deriv f t - deriv g t)
    ((hf.diff.and hg.diff).mono fun _ ht => ht.1.hasDerivAt.sub ht.2.hasDerivAt)
    (by rw [hf.first.deriv,hg.first.deriv]) (hf.second.sub hg.second)

theorem smul {u : ℝ → ℝ} {a' b' : ℝ} (hu : Jet u a' b') (hf : Jet f a b) :
    Jet (fun t => u t • f t) (a' • f 0 + u 0 • a)
      (b' • f 0 + a' • a + (a' • a + u 0 • b)) := by
  apply of_derivs (l := fun t => deriv u t • f t + u t • deriv f t)
  · exact (hu.diff.and hf.diff).mono fun _ ht =>
      (ht.1.hasDerivAt.smul ht.2.hasDerivAt).congr_deriv (add_comm _ _)
  · rw [hu.first.deriv,hf.first.deriv]
  · have h := (hu.second.smul hf.first).add (hu.first.smul hf.second)
    rw [hu.first.deriv,hf.first.deriv] at h
    exact h.congr_deriv (by abel)

theorem mul {u v : ℝ → ℝ} {a b c d : ℝ} (hu : Jet u a b) (hv : Jet v c d) :
    Jet (fun t => u t * v t) (a * v 0 + u 0 * c)
      (b * v 0 + a * c + (a * c + u 0 * d)) := hu.smul hv

theorem comp (hf : Jet f a b) {g : F → G} (hg : ContDiffAt ℝ 2 g (f 0)) :
    Jet (fun t => g (f t)) (fderiv ℝ g (f 0) a)
      (DD g (f 0) a a + fderiv ℝ g (f 0) b) := by
  apply of_derivs (l := fun t => fderiv ℝ g (f t) (deriv f t))
  · filter_upwards [hf.diff,hf.first.continuousAt.eventually (hg.eventually (by simp))]
      with t ht he
    exact (he.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt
  · rw [hf.first.deriv]
  · have h := (((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 hf.first).clm_apply hf.second
    rw [hf.first.deriv] at h
    exact h

theorem line (x a : F) : Jet (fun t : ℝ => x + t • a) a 0 := by
  simpa using (const x).add (id.smul (const a))

theorem along {f : F → G} {x : F} (hf : ContDiffAt ℝ 2 f x) (a : F) :
    Jet (fun t => f (x+t • a)) (fderiv ℝ f x a) (DD f x a a) := by
  have hc : ContDiffAt ℝ 2 f (x+(0:ℝ) • a) := by simpa
  simpa using (line x a).comp hc

theorem rpow {u : ℝ → ℝ} {a b : ℝ} (hu : Jet u a b) (hp : 0 < u 0) (r : ℝ) :
    Jet (fun t => u t ^ r) (r * u 0 ^ (r-1) * a)
      (r * ((r-1) * u 0 ^ (r-1-1) * a) * a + r * u 0 ^ (r-1) * b) := by
  apply of_derivs (l := fun t => r * u t ^ (r-1) * deriv u t)
  · filter_upwards [hu.diff,hu.first.continuousAt.eventually_ne hp.ne'] with t ht he
    exact (ht.hasDerivAt.rpow_const (p := r) (Or.inl he)).congr_deriv (by ring)
  · rw [hu.first.deriv]
  · have h := ((hu.first.rpow_const (p := r-1) (Or.inl hp.ne')).const_mul r).mul hu.second
    rw [hu.first.deriv] at h
    exact h.congr_deriv (by ring)

end Jet

end CapillaryLp

