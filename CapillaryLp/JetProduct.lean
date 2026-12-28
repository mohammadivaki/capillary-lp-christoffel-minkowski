import CapillaryLp.Jet

/-! # Pairs and bilinear pairings of curves -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Jet

variable {f : ℝ → F} {g : ℝ → G} {a b : F} {c d : G}

theorem prod (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => (f t,g t)) (a,c) (b,d) :=
  of_derivs (l := fun t => (deriv f t,deriv g t))
    ((hf.diff.and hg.diff).mono fun _ ht => ht.1.hasDerivAt.prodMk ht.2.hasDerivAt)
    (by rw [hf.first.deriv,hg.first.deriv]) (hf.second.prodMk hg.second)

theorem bilinear (L : F →L[ℝ] G →L[ℝ] V) (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => L (f t) (g t)) (L a (g 0) + L (f 0) c)
      (L b (g 0) + L a c + (L a c + L (f 0) d)) := by
  apply of_derivs (l := fun t => L (deriv f t) (g t) + L (f t) (deriv g t))
  · filter_upwards [hf.diff,hg.diff] with t ht ht'
    exact (L.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).clm_apply ht'.hasDerivAt
  · rw [hf.first.deriv,hg.first.deriv]
  · have he := ((L.hasFDerivAt.comp_hasDerivAt 0 hf.second).clm_apply hg.first).add
      ((L.hasFDerivAt.comp_hasDerivAt 0 hf.first).clm_apply hg.second)
    simp only [Function.comp_apply,hf.first.deriv,hg.first.deriv] at he
    exact he

theorem clm {g : ℝ → F} {f : ℝ → F →L[ℝ] G} {a b : F →L[ℝ] G} {c d : F}
    (hf : Jet f a b) (hg : Jet g c d) :
    Jet (fun t => f t (g t)) (a (g 0) + f 0 c)
      (b (g 0) + a c + (a c + f 0 d)) :=
  bilinear (ContinuousLinearMap.id ℝ _) hf hg

end Jet

theorem joint_left {f : F → G → ℝ} {a : F} {b : G}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (a,b)) (v : F) :
    HasDerivAt (fun t : ℝ => f (a+t • v) b)
      (fderiv ℝ (Function.uncurry f) (a,b) (v,0)) 0 := by
  have he := (Jet.line a v).prod (Jet.const b)
  have hc : ContDiffAt ℝ 2 (Function.uncurry f) (a+(0:ℝ) • v,b) := by simpa
  simpa only [zero_smul,add_zero] using! (he.comp hc).first

theorem joint_right {f : F → G → ℝ} {a : F} {b : G}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (a,b)) (v : G) :
    fderiv ℝ (Function.uncurry f) (a,b) (0,v) = fderiv ℝ (f a) b v ∧
    DD (Function.uncurry f) (a,b) (0,v) (0,v) = DD (f a) b v v := by
  have he := (Jet.const a).prod (Jet.line b v)
  have hc : ContDiffAt ℝ 2 (Function.uncurry f) (a,b+(0:ℝ) • v) := by simpa
  have hg := he.comp hc
  simp only [zero_smul,add_zero,Prod.mk_zero_zero,map_zero] at hg
  have hd : ContDiffAt ℝ 2 (f a) b := hf.comp b (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨hg.first.unique (Jet.along hd v).first,hg.unique (Jet.along hd v)⟩

theorem line_near {u : F → ℝ} {x : F} (hu : ContDiffAt ℝ 2 u x)
    (hp : 0 < u x) (v : F) : ∀ᶠ t : ℝ in 𝓝 0, 0 < u (x+t • v) := by
  have hd := (Jet.along hu v).first.continuousAt
  exact hd.eventually (lt_mem_nhds (by simpa))

set_option maxHeartbeats 500000 in
theorem DD_line_var {u : F → ℝ} {x : F} (hu : ContDiffAt ℝ 2 u x)
    (v : F) {g : ℝ → F} {a : F} (hg : HasDerivAt g a 0) :
    HasDerivAt (fun t : ℝ => fderiv ℝ u (x+t • v) (g t))
      (DD u x v (g 0) + fderiv ℝ u x a) 0 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have he : DifferentiableAt ℝ (fderiv ℝ u) (x+(0:ℝ) • v) := by simpa
  have ht := (he.hasFDerivAt.comp_hasDerivAt 0 (Jet.line x v).first).clm_apply hg
  simp only [zero_smul,add_zero,Function.comp_apply] at ht
  exact ht

theorem DD_line_const {u : F → ℝ} {x : F} (hu : ContDiffAt ℝ 2 u x)
    (v a : F) : HasDerivAt (fun t : ℝ => fderiv ℝ u (x+t • v) a) (DD u x v a) 0 := by
  simpa using DD_line_var hu v (hasDerivAt_const (0:ℝ) a)

end CapillaryLp

