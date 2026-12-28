import CapillaryLp.Parameters

/-! # Dependence on a parameter under composition -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ}
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set (E n)} {m d : ℕ}
  {F G : X → E n → Y}

theorem diff_near {f : X → Y} {x : X} (h : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ t in 𝓝 x, DifferentiableAt ℝ f t :=
  ((h.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ ht =>
    ht.differentiableAt (by simp)

theorem Mixed.pair {G : X → E n → Z} (h : Mixed s m d F) (h' : Mixed s m d G) :
    Mixed s m d (fun t x => (F t x,G t x)) := by
  induction d generalizing F G with
  | zero => exact ⟨fun _ hx => (h.smooth hx).prodMk (h'.smooth hx),h.spatial.prodMk h'.spatial⟩
  | succ d ih =>
    refine ⟨⟨fun _ hx => (h.smooth hx).prodMk (h'.smooth hx),h.spatial.prodMk h'.spatial⟩,fun v =>
      (ih (h.diff v) (h'.diff v)).congr ?_⟩
    intro x hx
    filter_upwards [diff_near (h.smooth hx),diff_near (h'.smooth hx)] with t ht ht'
    unfold pd
    rw [ht.fderiv_prodMk ht']
    rfl

theorem Mixed.ap {L : X → E n → Y →L[ℝ] Z} (h : Mixed s m d L) (h' : Mixed s m d F) :
    Mixed s m d (fun t x => L t x (F t x)) := by
  induction d generalizing F L with
  | zero => exact ⟨fun _ hx => (h.smooth hx).clm_apply (h'.smooth hx),h.spatial.clm_apply h'.spatial⟩
  | succ d ih =>
    refine ⟨⟨fun _ hx => (h.smooth hx).clm_apply (h'.smooth hx),h.spatial.clm_apply h'.spatial⟩,
      fun v => ((ih h.lower (h'.diff v)).add (ih (h.diff v) h'.lower)).congr ?_⟩
    intro x hx
    filter_upwards [diff_near (h.smooth hx),diff_near (h'.smooth hx)] with t ht ht'
    unfold pd
    rw [fderiv_clm_apply ht ht']
    rfl

theorem Seed.map {g : Y → Z} (h : Seed s m F)
    (hg : ∀ x ∈ s, ContDiffAt ℝ ∞ g (F 0 x)) : Seed s m (fun t x => g (F t x)) := by
  exact ⟨fun x hx => (hg x hx).comp (f:=fun t => F t x) 0 (h.1 x hx),fun x hx =>
    ((hg x hx).of_le (by simp : (m:WithTop ℕ∞) ≤ ∞)).comp_contDiffWithinAt x (h.2 x hx)⟩

theorem Mixed.map {g : Y → Z} (h : Mixed s m d F)
    (hg : ∀ x ∈ s, ContDiffAt ℝ ∞ g (F 0 x)) : Mixed s m d (fun t x => g (F t x)) := by
  induction d generalizing Z with
  | zero => exact h.seed.map hg
  | succ d ih =>
    have hh := ih (g:=fderiv ℝ g) h.lower (fun x hx => (hg x hx).fderiv_right (by simp))
    refine ⟨h.seed.map hg,fun v => (hh.ap (h.diff v)).congr ?_⟩
    intro x hx
    filter_upwards [diff_near (h.smooth hx),(h.smooth hx).continuousAt.eventually (diff_near (hg x hx))]
      with t ht ht'
    unfold pd
    exact congrArg (fun L : X →L[ℝ] Z => L v) (fderiv_comp _ ht' ht)

theorem Mixed.pre (h : Mixed s m d F) (L : W →L[ℝ] X) :
    Mixed s m d (fun t => F (L t)) := by
  have hc : Seed s m (fun t => F (L t)) := by
    refine ⟨fun x hx => ?_,by simpa using h.spatial⟩
    have hh : ContDiffAt ℝ ∞ (fun t => F t x) (L 0) := by rw [map_zero]; exact h.smooth hx
    exact hh.comp _ L.contDiff.contDiffAt
  induction d generalizing F with
  | zero => exact hc
  | succ d ih =>
    refine ⟨hc,fun v => ?_⟩
    have hi := h.diff (L v)
    have hc' : Seed s m (fun t => pd F (L v) (L t)) := by
      refine ⟨fun x hx => ?_,by simpa using hi.spatial⟩
      have hh : ContDiffAt ℝ ∞ (fun t => pd F (L v) t x) (L 0) := by rw [map_zero]; exact hi.smooth hx
      exact hh.comp _ L.contDiff.contDiffAt
    refine (ih hi hc').congr ?_
    intro x hx
    have hL : Tendsto L (𝓝 0) (𝓝 0) := by simpa using L.continuous.tendsto 0
    filter_upwards [hL.eventually (diff_near (h.smooth hx))] with t ht
    exact congrArg (fun A : W →L[ℝ] Y => A v)
      (ht.hasFDerivAt.comp t L.hasFDerivAt).fderiv

end CapillaryLp.DiskSpace

