import CapillaryLp.BilinearRelation
import CapillaryLp.HolderEquiv

/-! # Multiplication on the even Hölder space of any order -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open HolderModel

variable {M : HolderModel n R α (m+2) ℝ} {N : HolderModel n R α m ℝ}
    {J : HolderModel n R α (m+1) ℝ} {k : ℕ} {F G : X → E n → ℝ}

theorem HolderModel.bilinear (N : HolderModel n R α m ℝ) (hr : RangeCondition R α) :
    ∃ B : N.Even →L[ℝ] N.Even →L[ℝ] N.Even, ∀ f g,
      EqOn (N.function (B f g)) (fun x => N.function f x * N.function g x) (disk n R) := by
  let P (p : disk n R) := (N.atPoint p).smulRight (N.atPoint p)
  have he (f g : N.Even) (p : disk n R) :
      P p f g = N.function f p * N.function g p := by
    simp [P,N.atPoint_apply]
  have hx (f g : N.Even) : ∃! v, ∀ p : disk n R, P p f g = N.atPoint p v := by
    have hc := (N.function_reg f).mul (N.function_reg g) hr.low
    have hp : EvenOn R (fun x => N.function f x * N.function g x) := by
      intro x hx
      simp only [N.parity f x hx,N.parity g x hx]
    obtain ⟨v,hv⟩ := N.of_even hr.low hc hp
    have h (p : disk n R) : P p f g = N.atPoint p v :=
      by rw [he,N.atPoint_apply,hv p.2]
    refine ⟨v,h,fun u hu => N.ext_even hr.pos fun x hx => ?_⟩
    exact (N.atPoint_apply ⟨x,hx⟩ _).symm.trans
      ((hu ⟨x,hx⟩).symm.trans ((h ⟨x,hx⟩).trans (N.atPoint_apply _ _)))
  obtain ⟨B,hB⟩ := relation_bilinear P N.atPoint hx
  refine ⟨B,fun f g x hx => ?_⟩
  have hh := hB f g ⟨x,hx⟩
  rw [he,N.atPoint_apply] at hh
  exact hh.symm

def SmoothField (N : HolderModel n R α m ℝ) (F : X → E n → ℝ) : Prop :=
  ∃ G : X → N.Even, ContDiff ℝ ∞ G ∧ ∀ z, EqOn (N.function (G z)) (F z) (disk n R)

namespace SmoothField

theorem congr (h : SmoothField N F) (he : ∀ z, EqOn (F z) (G z) (disk n R)) :
    SmoothField N G := by
  obtain ⟨H,hH,hh⟩ := h
  exact ⟨H,hH,fun z => (hh z).trans (he z)⟩

theorem mul (h : SmoothField N F) (h' : SmoothField N G) (hr : RangeCondition R α) :
    SmoothField N (fun z x => F z x * G z x) := by
  obtain ⟨A,hA,hf⟩ := h
  obtain ⟨B,hB,hg⟩ := h'
  obtain ⟨L,hL⟩ := N.bilinear hr
  exact ⟨_,(L.contDiff.comp hA).clm_apply hB,fun z x hx =>
    (hL _ _ hx).trans (congrArg₂ (· * ·) (hf z hx) (hg z hx))⟩

theorem add (h : SmoothField N F) (h' : SmoothField N G) :
    SmoothField N (fun z x => F z x + G z x) := by
  obtain ⟨A,hA,hf⟩ := h
  obtain ⟨B,hB,hg⟩ := h'
  refine ⟨_,hA.add hB,fun z x hx => ?_⟩
  change N.function (A z + B z) x = _
  rw [← N.atPoint_apply ⟨x,hx⟩,map_add,N.atPoint_apply,N.atPoint_apply,hf z hx,hg z hx]

theorem fixed (hr : RangeCondition R α) (hu : Smooth R u) (he : EvenOn R u) :
    SmoothField N (fun _ : X => u) := by
  obtain ⟨v,hv⟩ := N.of_even hr.low (regular_smooth hr.high.le hu m) he
  exact ⟨fun _ => v,contDiff_const,fun _ => hv⟩

theorem const (hr : RangeCondition R α) (c : ℝ) :
    SmoothField N (fun _ : X => fun _ => c) :=
  fixed hr (fun _ _ => contDiffAt_const) (fun _ _ => rfl)

theorem sum (hr : RangeCondition R α) {T : ι → X → E n → ℝ}
    (s : Finset ι) (ht : ∀ i, SmoothField N (T i)) :
    SmoothField N (fun z x => ∑ i ∈ s, T i z x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (N:=N) (X:=X) hr 0
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (ht i).add ih

theorem prod (hr : RangeCondition R α) {T : ι → X → E n → ℝ}
    (s : Finset ι) (ht : ∀ i, SmoothField N (T i)) :
    SmoothField N (fun z x => ∏ i ∈ s, T i z x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (N:=N) (X:=X) hr 1
  | @insert i s hi ih => simpa only [Finset.prod_insert hi] using (ht i).mul ih hr

end SmoothField

end CapillaryLp.DiskSpace

