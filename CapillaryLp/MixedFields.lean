import CapillaryLp.MixedComposition
import CapillaryLp.Higher

/-! # Operations on fields with differentiable parameter dependence -/
noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {n : ℕ}
variable {X Y Z W : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {s : Set (E n)} {m d : ℕ}
  {F G : X → E n → Y}

theorem mixed_zero (s : Set (E n)) (m d : ℕ) :
    Mixed s m d (fun _ : X => fun _ => (0:Y)) := by
  induction d with
  | zero => exact ⟨fun _ _ => contDiffAt_const,contDiffOn_const⟩
  | succ d ih =>
    refine ⟨ih.seed,fun _ => ih.congr ?_⟩
    intro x _
    exact Eventually.of_forall fun _ => by simp [pd]

theorem static {f : E n → Y} (hf : ContDiffOn ℝ m f s) :
    AllMixed s m (fun _ : X => f) := by
  rintro (_|d)
  · exact ⟨fun _ _ => contDiffAt_const,hf⟩
  refine ⟨⟨fun _ _ => contDiffAt_const,hf⟩,fun v => (mixed_zero s m d).congr ?_⟩
  exact fun _ _ => Eventually.of_forall fun _ => by simp [pd]

namespace AllMixed

theorem spatial (h : AllMixed s m F) : ContDiffOn ℝ m (F 0) s := (h 0).spatial

theorem diff (h : AllMixed s m F) (v : X) : AllMixed s m (pd F v) :=
  fun d => (h (d+1)).diff v

theorem pre (h : AllMixed s m F) (L : W →L[ℝ] X) : AllMixed s m (fun t => F (L t)) :=
  fun d => (h d).pre L

theorem congr (h : AllMixed s m F) (he : ∀ x ∈ s, ∀ᶠ t in 𝓝 (0:X), G t x = F t x) :
    AllMixed s m G := fun d => (h d).congr he

theorem ext (h : AllMixed s m F) (he : ∀ t, EqOn (G t) (F t) s) :
    AllMixed s m G := h.congr fun _ hx => Eventually.of_forall fun t => he t hx

theorem pair {G : X → E n → Z} (h : AllMixed s m F) (h' : AllMixed s m G) :
    AllMixed s m (fun t x => (F t x,G t x)) := fun d => (h d).pair (h' d)

theorem map {g : Y → Z} (h : AllMixed s m F) (hg : ∀ x ∈ s, ContDiffAt ℝ ∞ g (F 0 x)) :
    AllMixed s m (fun t x => g (F t x)) := fun d => (h d).map hg

theorem linear (h : AllMixed s m F) (L : Y →L[ℝ] Z) :
    AllMixed s m (fun t x => L (F t x)) := h.map (fun _ _ => L.contDiff.contDiffAt)

theorem ap {L : X → E n → Y →L[ℝ] Z} (h : AllMixed s m L) (h' : AllMixed s m F) :
    AllMixed s m (fun t x => L t x (F t x)) := fun d => (h d).ap (h' d)

theorem add (h : AllMixed s m F) (h' : AllMixed s m G) :
    AllMixed s m (fun t x => F t x + G t x) := fun d => (h d).add (h' d)

theorem sub (h : AllMixed s m F) (h' : AllMixed s m G) :
    AllMixed s m (fun t x => F t x - G t x) :=
  (h.pair h').map (g:=fun p => p.1-p.2) (fun _ _ => contDiffAt_fst.sub contDiffAt_snd)

theorem smul {f : X → E n → ℝ} (h : AllMixed s m f) (h' : AllMixed s m F) :
    AllMixed s m (fun t x => f t x • F t x) :=
  (h.pair h').map (g:=fun p => p.1 • p.2) (fun _ _ => contDiffAt_fst.smul contDiffAt_snd)

theorem sum {ι : Type} {L : ι → X → E n → Y} (S : Finset ι)
    (h : ∀ i, AllMixed s m (L i)) : AllMixed s m (fun t x => ∑ i ∈ S, L i t x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact fun d => mixed_zero s m d
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

variable {f g : X → E n → ℝ}

theorem mul (h : AllMixed s m f) (h' : AllMixed s m g) :
    AllMixed s m (fun t x => f t x * g t x) := h.smul h'

theorem div (h : AllMixed s m f) (h' : AllMixed s m g) (hne : ∀ x ∈ s, g 0 x ≠ 0) :
    AllMixed s m (fun t x => f t x / g t x) :=
  (h.pair h').map (g:=fun p => p.1/p.2) fun x hx => contDiffAt_fst.div contDiffAt_snd (hne x hx)

end AllMixed

end CapillaryLp.DiskSpace

