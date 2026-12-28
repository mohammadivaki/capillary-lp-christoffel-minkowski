import CapillaryLp.ClosedHolder

/-! # The chain rule in the finite-order Hölder classes -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}


theorem Regular.linear (h : Regular R α m f) (L : X →L[ℝ] Y) :
    Regular R α m (fun x => L (f x)) := by
  induction m generalizing X Y with
  | zero => exact h.holds.clm L
  | succ m ih =>
    obtain ⟨hb,D,hD,hd⟩ := h
    exact ⟨hb.clm L,_,ih hD (ContinuousLinearMap.compL ℝ (E n) X Y L),
      fun x hx => L.hasFDerivAt.comp_hasFDerivWithinAt x (hd _ hx)⟩

theorem Regular.prod (h : Regular R α m f) (hg : Regular R α m g) :
    Regular R α m (fun x => (f x,g x)) := by
  induction m generalizing X Y with
  | zero => exact h.holds.prod hg.holds
  | succ m ih =>
    obtain ⟨hb,D,hD,hd⟩ := h
    obtain ⟨hc,G,hG,he⟩ := hg
    refine ⟨hb.prod hc,fun x => (D x).prod (G x),?_,fun _ hx => (hd _ hx).prodMk (he _ hx)⟩
    exact (ih hD hG).linear (ContinuousLinearMap.prodₗᵢ (𝕜:=ℝ) (E:=E n) (F:=X) (G:=Y) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

theorem Regular.post (h : Regular R α m f) (hα : 0 < α) {P : X → Y}
    (hp : ∀ x ∈ disk n R, ContDiffAt ℝ ∞ P (f x)) : Regular R α m (fun x => P (f x)) := by
  induction m generalizing X Y with
  | zero => exact h.holds.comp hα (disk_compact _ _) fun _ hx => (hp _ hx).of_le (by simp)
  | succ m ih =>
    have hb := h.holds.comp hα (disk_compact _ _) (g:=P)
      fun _ hx => (hp _ hx).of_le (by simp)
    have hc := h.down
    obtain ⟨_,D,hD,hd⟩ := h
    have hg := ih (hc.prod hD) (P:=fun z => (fderiv ℝ P z.1).comp z.2)
      (fun x hx => (((hp _ hx).fderiv_right (m:=∞) (by simp)).comp
        (f x,D x) contDiffAt_fst).clm_comp contDiffAt_snd)
    exact ⟨hb,_,hg,fun x hx => ((hp _ hx).differentiableAt (by simp)).hasFDerivAt.comp_hasFDerivWithinAt
      x (hd _ hx)⟩

theorem Regular.map (h : Regular R α m f) (hα : 0 < α) {P : X → Y}
    (hp : ContDiff ℝ ∞ P) : Regular R α m (fun x => P (f x)) :=
  h.post hα (fun _ _ => hp.contDiffAt)

theorem Regular.pre {G : E n → E n} (h : Regular R α m f) (hr : RangeCondition R α)
    (hg : Smooth R G) (hm : MapsTo G (disk n R) (disk n R)) :
    Regular R α m (fun x => f (G x)) := by
  obtain ⟨K,hK⟩ := compact_lipschitz (disk_compact n R) (f:=G)
    (fun _ hx => (hg _ hx).of_le (by simp))
  induction m generalizing X with
  | zero => exact h.holds.pre hK hm
  | succ m ih =>
    obtain ⟨hb,D,hD,hd⟩ := h
    have ht := ((ih hD).prod (regular_smooth hr.high.le (smooth_d hg) m)).map
      (P:=fun p => p.1.comp p.2) hr.low (contDiff_fst.clm_comp contDiff_snd)
    exact ⟨hb.pre hK hm,_,ht,fun x hx => (hd _ (hm hx)).comp x
      ((hg _ hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt hm⟩


end CapillaryLp.DiskSpace

