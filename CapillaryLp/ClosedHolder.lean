import CapillaryLp.HigherEstimates

/-! # The finite-order Hölder classes on the closed ball -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}


/-- The derivatives extend to the rim with the same Hölder exponent. -/
def Regular {n : ℕ} (R : ℝ) (α : ℝ≥0) : ℕ → {X : Type} → [NormedAddCommGroup X] →
    [NormedSpace ℝ X] → (E n → X) → Prop
  | 0, _, _, _, f => Holds α f (disk n R)
  | m+1, X, _, _, f => Holds α f (disk n R) ∧ ∃ D : E n → E n →L[ℝ] X,
      Regular R α m D ∧ ∀ x ∈ disk n R, HasFDerivWithinAt f (D x) (disk n R) x

theorem Regular.holds (h : Regular R α m f) : Holds α f (disk n R) := by
  cases m with
  | zero => exact h
  | succ => exact h.1

theorem Regular.cont (h : Regular R α m f) (hα : 0 < α) : ContinuousOn f (disk n R) :=
  h.holds.cont hα

theorem Regular.congr (h : Regular R α m f) (he : EqOn f f' (disk n R)) :
    Regular R α m f' := by
  cases m with
  | zero => exact h.holds.congr he
  | succ m =>
    obtain ⟨hh,D,hD,hd⟩ := h
    exact ⟨hh.congr he,D,hD,fun x hx => (hd x hx).congr he.symm (he.symm hx)⟩

theorem Regular.down (h : Regular R α (m+1) f) : Regular R α m f := by
  induction m generalizing X with
  | zero => exact h.1
  | succ m ih =>
    obtain ⟨hf,D,hD,hd⟩ := h
    exact ⟨hf,D,ih hD,hd⟩

theorem Regular.of_le (h : Regular R α m f) (hj : j ≤ m) : Regular R α j f := by
  induction hj with
  | refl => exact h
  | step _ ih => exact ih h.down

theorem Regular.derivative (h : Regular R α (m+1) f) (hR : 0 < R)
    (hd : ∀ x ∈ disk n R, HasFDerivWithinAt f (D x) (disk n R) x) :
    Regular R α m D := by
  obtain ⟨_,G,hG,hg⟩ := h
  exact hG.congr (fun _ hx => (disk_unique n hR _ hx).eq (hg _ hx) (hd _ hx))

theorem Regular.has (h : Regular R α (m+1) f) (hR : 0 < R) (hx : x ∈ disk n R) :
    HasFDerivWithinAt f (fderivWithin ℝ f (disk n R) x) (disk n R) x := by
  obtain ⟨_,_,_,hd⟩ := h
  rw [(hd _ hx).fderivWithin (disk_unique n hR _ hx)]
  exact hd _ hx

theorem Regular.within (h : Regular R α (m+1) f) (hR : 0 < R) :
    Regular R α m (fderivWithin ℝ f (disk n R)) :=
  h.derivative hR (fun _ hx => h.has hR hx)

theorem Regular.diff (h : Regular R α (m+1) f) (hR : 0 < R)
    (hd : ∀ x ∈ disk n R, DifferentiableAt ℝ f x) :
    Regular R α m (fderiv ℝ f) :=
  h.derivative hR (fun _ hx => (hd _ hx).hasFDerivAt.hasFDerivWithinAt)

theorem Regular.cd (h : Regular R α m f) (hR : 0 < R) (hα : 0 < α) :
    ContDiffOn ℝ m f (disk n R) := by
  induction m generalizing X with
  | zero => exact contDiffOn_zero.mpr (h.cont hα)
  | succ m ih =>
    rw [Nat.cast_succ]
    obtain ⟨_,D,hD,hd⟩ := h
    exact (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (disk_unique n hR)).mpr
      ⟨by simp,D,ih hD,hd⟩

theorem Regular.extension [CompleteSpace X] (h : Regular R α m f) (hR : 0 < R) (hα : 0 < α) :
    ∃ g : E n → X, ContDiff ℝ m g ∧ EqOn g f (disk n R) ∧ Regular R α m g := by
  obtain ⟨g,hg,he⟩ := extend_disk (m:=(m:ℕ∞)) hR (by simpa using h.cd hR hα)
  exact ⟨g,by simpa using hg,he,h.congr he.symm⟩

theorem regular_smooth (hα : α ≤ 1) (hf : Smooth R f) (m : ℕ) : Regular R α m f := by
  have hh : Holds α f (disk n R) :=
    holds_c1 hα (disk_compact _ _) (fun _ hx => (hf _ hx).of_le (by simp))
  induction m generalizing X with
  | zero => exact hh
  | succ m ih =>
    have hd := smooth_d hf
    exact ⟨hh,_,ih hd (holds_c1 hα (disk_compact _ _) fun _ hx => (hd _ hx).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)),
      fun _ hx => ((hf _ hx).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt⟩


end CapillaryLp.DiskSpace

