import CapillaryLp.UniformSchauder

/-! # Uniform estimates for iterated derivatives on the disk -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F H : ι → E n → X} {G : ι → E n → Y}
    {V : E n → E n} {m : ℕ}

structure RangeCondition (R : ℝ) (α : ℝ≥0) : Prop where
  pos : 0 < R
  low : 0 < α
  high : α < 1

structure Tangent (R : ℝ) (V : E n → E n) : Prop where
  reg : Smooth R V
  tangent : ∀ x, ‖x‖ = R → ⟪x,V x⟫ = 0
  radial : ∀ x, ‖x‖ = R → fderiv ℝ V x x = V x

theorem smooth_d {f : E n → X} (hf : Smooth R f) : Smooth R (fderiv ℝ f) :=
  fun _ hx => (hf _ hx).fderiv_right (m:=∞) (by simp)

def fieldD (V : E n → E n) (F : ι → E n → X) (i : ι) (x : E n) := fderiv ℝ (F i) x (V x)
def fixedD (b : E n) (F : ι → E n → X) := fieldD (fun _ => b) F

theorem field_smooth (hV : Smooth R V) (hf : ∀ i, Smooth R (F i)) (i : ι) :
    Smooth R (fieldD V F i) :=
  fun _ hx => (smooth_d (hf i) _ hx).clm_apply (hV _ hx)

/-- Each step specifies which first derivatives are to be estimated next. -/
inductive Orders (n : ℕ) where
  | base
  | next (fields : (E n → E n) → Prop) (d : Orders n)
  | all (f : ℕ → Orders n)

def Bounded (R : ℝ) (α : ℝ≥0) : Orders n → (ι → E n → X) → Prop
  | .base, F => RangeCondition R α ∧ (∀ i, Smooth R (F i)) ∧ Uniform α F (disk n R)
  | .next fields d, F => Bounded R α d F ∧
      ∀ V, Smooth R V → fields V → Bounded R α d (fieldD V F)
  | .all f, F => ∀ j, Bounded R α (f j) F

variable {d : Orders n}

theorem Bounded.base (h : Bounded R α d F) : Bounded R α .base F := by
  induction d with
  | base => exact h
  | next _ _ ih => exact ih h.1
  | all _ ih => exact ih 0 (h 0)

theorem Bounded.range (h : Bounded R α d F) : RangeCondition R α := h.base.1

theorem Bounded.smooth (h : Bounded R α d F) : ∀ i, Smooth R (F i) := h.base.2.1

theorem Bounded.uniform (h : Bounded R α d F) : Uniform α F (disk n R) := h.base.2.2

theorem Bounded.congr (h : Bounded R α d F) (hh : ∀ i, Smooth R (H i))
    (he : ∀ i, EqOn (F i) (H i) (disk n R)) : Bounded R α d H := by
  induction d generalizing F H with
  | base => exact ⟨h.range,hh,h.uniform.congr he⟩
  | all _ ih => exact fun j => ih j (h j) hh he
  | next s d ih =>
    refine ⟨ih h.1 hh he,fun V hV hs => ih (h.2 V hV hs) (field_smooth hV hh) ?_⟩
    intro i x hx
    unfold fieldD
    rw [disk_deriv_eq h.range.pos hx ((h.smooth i _ hx).differentiableAt (by simp))
      ((hh i _ hx).differentiableAt (by simp)) (he i)]

theorem Bounded.eq (h : Bounded R α d F) (he : ∀ i x, F i x = H i x) : Bounded R α d H :=
  (show F = H from funext fun i => funext (he i)) ▸ h

theorem Bounded.prod (h : Bounded R α d F) (hg : Bounded R α d G) :
    Bounded R α d (fun i x => (F i x,G i x)) := by
  induction d generalizing F G with
  | base =>
    exact ⟨h.range,fun i _ hx => (h.smooth i _ hx).prodMk (hg.smooth i _ hx),h.uniform.prod hg.uniform⟩
  | all _ ih => exact fun j => ih j (h j) (hg j)
  | next s d ih =>
    refine ⟨ih h.1 hg.1,fun V hV hs => ?_⟩
    refine (ih (h.2 V hV hs) (hg.2 V hV hs)).congr (field_smooth hV
      (fun i _ hx => (h.smooth i _ hx).prodMk (hg.smooth i _ hx))) ?_
    intro i x hx
    dsimp only [fieldD]
    have he := ((h.smooth i _ hx).differentiableAt (by simp)).hasFDerivAt.prodMk
      ((hg.smooth i _ hx).differentiableAt (by simp)).hasFDerivAt
    rw [he.fderiv]
    rfl

end CapillaryLp.DiskSpace

