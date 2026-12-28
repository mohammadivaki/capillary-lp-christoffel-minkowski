import CapillaryLp.AreaFamily

/-! # Uniform estimates for all iterated tangential derivatives -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {F H : ι → E n → X} {G : ι → E n → Y}
    {V : E n → E n} {m : ℕ}

variable {d : Orders n}

open Matrix
open scoped Matrix.Norms.Elementwise

variable {A : ι → E n → DualMat n} {U W : ι → E n → ℝ} {k : ℕ}


theorem HighInput.tangential (h : HighInput R k α U) (m : ℕ) :
    Bounded R α (tang n R m) (fun i => D2 (U i)) := by
  induction m with
  | zero => exact ⟨h.range,fun i => smooth_d (smooth_d (h.smooth i)),h.hess⟩
  | succ m ih =>
    have hg := (tangential_up (fun i => smooth_d (h.smooth i)) h.grad ih).lower
    have hu := tangential_up h.smooth h.value hg
    have ht := h.rhs _ hu
    have ha := ih.coefficients (weightFamily_bound (ι:=ι) h.range _) k
    refine ⟨ih,fun V _ hV => ?_⟩
    have hl := area_linearHess h.high.le h.smooth hV.reg ih (ht.tangent hV)
    have hs := trace_linearHess hV.reg h.smooth ha hg ih hl
    have hv := (hu.tangent hV).uniform
    have hd := (field_first hV.reg h.smooth hg ih).uniform
    have hf := linear_tangential (Nat.zero_lt_of_lt h.high) h.common
      (field_smooth hV.reg h.smooth)
      (fun i => hV.robin h.range.pos (h.cap i).reg (h.cap i).robin) hv hd ha hs
    exact field_second hV.reg h.smooth hg ih hf

theorem Bounded.along [FiniteDimensional ℝ X] (h : Bounded R α (orders n R m) F)
    (hV : Tangent R V) : Bounded R α (orders n R m) (fieldD V F) := by
  induction m generalizing F with
  | zero => exact fun j => (show Bounded R α (tang n R (j+1)) F from h (j+1)).tangent hV
  | succ m ih =>
    refine upgrade (ih h.down) ?_
    intro b
    have hv : Smooth R (fun x => fderiv ℝ V x b) :=
      fun _ hx => (smooth_d hV.reg _ hx).clm_apply contDiffAt_const
    refine ((h.regular.clm_var hv).add (ih (h.fixed b))).congr
      (field_smooth (fun _ _ => contDiffAt_const) (field_smooth hV.reg h.smooth)) ?_
    intro i x hx
    have hf : ContDiffAt ℝ 2 (F i) x := (h.smooth i _ hx).of_le (by simp)
    change _ + fderiv ℝ (fun y => fderiv ℝ (F i) y b) x (V x) =
      fderiv ℝ (fun y => fderiv ℝ (F i) y (V y)) x b
    rw [D_field hf ((hV.reg _ hx).differentiableAt (by simp)),D_direction hf]
    exact congrArg (_ + ·) ((hf.isSymmSndFDerivAt (by simp)).eq _ _)

theorem ordinary_up [FiniteDimensional ℝ X] (hf : ∀ i, Smooth R (F i))
    (h : Uniform α F (disk n R))
    (hg : Bounded R α (orders n R m) (fun i => fderiv ℝ (F i))) :
    Bounded R α (orders n R (m+1)) F := by
  apply upgrade _ (fun b => hg.eval b)
  induction m with
  | zero => exact fun j => (tangential_up hf h (m:=j) (hg j)).lower
  | succ m ih => exact upgrade (ih hg.down) fun b => hg.down.eval b


end CapillaryLp.DiskSpace

