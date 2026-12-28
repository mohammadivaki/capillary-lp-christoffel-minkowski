import CapillaryLp.FieldBounds

/-! # Higher tangential estimates for a family of linear Robin problems -/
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

theorem trace_smooth (hA : ∀ i, Smooth R (A i)) (hu : ∀ i, Smooth R (U i)) (i : ι) :
    Smooth R (principalTrace A U i) :=
  fun x hx => (hA _ _ hx).clm_apply ((matOf n).contDiff.contDiffAt.comp x
    (smooth_d (smooth_d (hu i)) _ hx))

theorem trace_field (hA : ∀ i, Smooth R (A i)) (hu : ∀ i, Smooth R (U i))
    (V : E n → E n) (i : ι) (hx : x ∈ disk n R) :
    principalTrace A (fieldD V U) i x = fieldD V (principalTrace A U) i x -
      principalTrace (fieldD V A) U i x + A i x (matOf n (comm V U i x)) := by
  have hh : ContDiffAt ℝ 3 (U i) x := (hu i x hx).of_le (by simp)
  have hc : DifferentiableAt ℝ (Hess (U i)) x := (cd3_Hess hh).differentiableAt (by simp)
  have hd : DifferentiableAt ℝ (A i) x := (hA i x hx).differentiableAt (by simp)
  have he : fieldD V (principalTrace A U) i x = A i x (matOf n (D3 (U i) x (V x))) +
      principalTrace (fieldD V A) U i x := by
    change fderiv ℝ (fun y => A i y (Hess (U i) y)) x (V x) = _
    refine (congrArg (fun L : E n →L[ℝ] ℝ => L (V x)) (fderiv_clm_apply hd hc)).trans ?_
    exact congrArg (fun M => A i x M + principalTrace (fieldD V A) U i x) (D_Hess hh (V x))
  rw [he,add_sub_cancel_right,comm,map_sub,matOf_Hess,map_sub]
  change A i x (Hess (fieldD V U i) x) = _ + (_ - A i x (matOf n (D3 (U i) x (V x))))
  ring

theorem trace_next (hV : Tangent R V) (hu : ∀ i, Smooth R (U i))
    (ha : Bounded R α (tang n R (m+1)) A)
    (ht : Bounded R α (tang n R (m+1)) (principalTrace A U))
    (hg : Bounded R α (tang n R m) (fun i => fderiv ℝ (U i)))
    (hh : Bounded R α (tang n R m) (fun i => D2 (U i))) :
    Bounded R α (tang n R m) (principalTrace A (fieldD V U)) := by
  have hc := (comm_bound hV.reg hu hg hh).linear (matOf n)
  exact (((ht.tangent hV).sub ((ha.tangent hV).trace hh)).add
    (Bounded.ap (X:=Mat n) (Y:=ℝ) ha.lower hc)).congr
      (trace_smooth ha.smooth (field_smooth hV.reg hu))
      fun i _ hx => (trace_field ha.smooth hu V i hx).symm

theorem linear_tangential (hn : 0 < n) (h : Common R α A) (hu : ∀ i, Smooth R (U i))
    (hr : ∀ i, Robin R (U i)) (hv : Uniform α U (disk n R))
    (hd : Uniform α (fun i => fderiv ℝ (U i)) (disk n R))
    (ha : Bounded R α (tang n R m) A)
    (ht : Bounded R α (tang n R m) (principalTrace A U)) :
    Bounded R α (tang n R m) (fun i => D2 (U i)) := by
  induction m generalizing U with
  | zero =>
    exact ⟨ha.range,fun i => smooth_d (smooth_d (hu i)),h.schauder hn ha.range.pos ha.range.low
      ha.range.high (fun i => (hu i).reg) hr hv hd ht.uniform⟩
  | succ m ih =>
    have hh := ih hu hr hv hd ha.lower ht.lower
    have hg := (tangential_up (fun i => smooth_d (hu i)) hd hh).lower
    refine ⟨hh,fun V _ hV => ?_⟩
    have hf := (hg.clm_var hV.reg).uniform
    have hc := (field_first hV.reg hu hg hh).uniform
    have he := ih (field_smooth hV.reg hu)
      (fun i => hV.robin ha.range.pos (hu i).reg (hr i)) hf hc ha.lower
      (trace_next hV hu ha ht hg hh)
    exact field_second hV.reg hu hg hh he

end CapillaryLp.DiskSpace

