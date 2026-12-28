import CapillaryLp.Basic

/-! # Spatial regularity of parameter derivatives at a fixed parameter -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ}
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set (E n)} {m d : ℕ}
  {F G : X → E n → Y}

def pd (F : X → E n → Y) (v t : X) (x : E n) :=
  fderiv ℝ (fun r => F r x) t v

def Seed (s : Set (E n)) (m : ℕ) (F : X → E n → Y) : Prop :=
  (∀ x ∈ s, ContDiffAt ℝ ∞ (fun t => F t x) 0) ∧ ContDiffOn ℝ m (F 0) s

def Mixed (s : Set (E n)) (m : ℕ) : ℕ → (X → E n → Y) → Prop
  | 0, F => Seed s m F
  | d+1, F => Seed s m F ∧ ∀ v, Mixed s m d (pd F v)

def AllMixed (s : Set (E n)) (m : ℕ) (F : X → E n → Y) : Prop :=
  ∀ d, Mixed s m d F

theorem Mixed.seed (h : Mixed s m d F) : Seed s m F := by
  cases d
  · exact h
  · exact h.1

theorem Mixed.smooth (h : Mixed s m d F) {x : E n} (hx : x ∈ s) :
    ContDiffAt ℝ ∞ (fun t => F t x) 0 := h.seed.1 x hx

theorem Mixed.spatial (h : Mixed s m d F) : ContDiffOn ℝ m (F 0) s := h.seed.2

theorem Mixed.diff (h : Mixed s m (d+1) F) (v : X) : Mixed s m d (pd F v) := h.2 v

theorem Mixed.lower (h : Mixed s m (d+1) F) : Mixed s m d F := by
  induction d generalizing F with
  | zero => exact h.seed
  | succ d ih => exact ⟨h.seed,fun v => ih (h.diff v)⟩

theorem Mixed.congr (h : Mixed s m d F)
    (he : ∀ x ∈ s, ∀ᶠ t in 𝓝 (0:X), G t x = F t x) : Mixed s m d G := by
  induction d generalizing F G with
  | zero => exact ⟨fun x hx => (h.smooth hx).congr_of_eventuallyEq (he _ hx),
      h.spatial.congr (fun _ hx => (he _ hx).self_of_nhds)⟩
  | succ d ih =>
    refine ⟨⟨fun x hx => (h.smooth hx).congr_of_eventuallyEq (he _ hx),
      h.spatial.congr (fun _ hx => (he _ hx).self_of_nhds)⟩,fun v => ih (h.diff v) ?_⟩
    intro x hx
    have hh : (fun t => G t x) =ᶠ[𝓝 (0:X)] fun t => F t x := he _ hx
    exact (hh.fderiv (𝕜:=ℝ)).mono fun _ ht => congrArg (fun L : X →L[ℝ] Y => L v) ht

theorem Mixed.add (h : Mixed s m d F) (h' : Mixed s m d G) :
    Mixed s m d (fun t x => F t x + G t x) := by
  induction d generalizing F G with
  | zero => exact ⟨fun _ hx => (h.smooth hx).add (h'.smooth hx),h.spatial.add h'.spatial⟩
  | succ d ih =>
    refine ⟨⟨fun _ hx => (h.smooth hx).add (h'.smooth hx),h.spatial.add h'.spatial⟩,fun v =>
      (ih (h.diff v) (h'.diff v)).congr ?_⟩
    intro x hx
    filter_upwards [((h.smooth hx).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp),
      ((h'.smooth hx).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)] with t ht ht'
    unfold pd
    rw [fderiv_fun_add (ht.differentiableAt (by simp)) (ht'.differentiableAt (by simp))]
    rfl

end CapillaryLp.DiskSpace

