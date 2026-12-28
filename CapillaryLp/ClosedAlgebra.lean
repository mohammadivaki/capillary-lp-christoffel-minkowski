import CapillaryLp.ClosedCalculus

/-! # Products and linear operations in Hölder classes -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}


namespace Regular

variable {L : E n → X →L[ℝ] Y}

theorem ap (h : Regular R α m L) (hf : Regular R α m f) (hα : 0 < α) :
    Regular R α m (fun x => L x (f x)) :=
  (h.prod hf).map (P:=fun z => z.1 z.2) hα (contDiff_fst.clm_apply contDiff_snd)

theorem eval (h : Regular R α m L) (a : X) : Regular R α m (fun x => L x a) :=
  h.linear (ContinuousLinearMap.apply ℝ Y a)

theorem mul (h : Regular R α m u) (hv : Regular R α m v) (hα : 0 < α) :
    Regular R α m (fun x => u x * v x) :=
  (h.prod hv).map (P:=fun z => z.1*z.2) hα (contDiff_fst.mul contDiff_snd)

theorem smul (h : Regular R α m u) (hf : Regular R α m f) (hα : 0 < α) :
    Regular R α m (fun x => u x • f x) :=
  (h.prod hf).map (P:=fun z => z.1 • z.2) hα (contDiff_fst.smul contDiff_snd)

theorem add (h : Regular R α m f) (hf : Regular R α m f') :
    Regular R α m (fun x => f x + f' x) :=
  (h.prod hf).linear (ContinuousLinearMap.fst ℝ X X + ContinuousLinearMap.snd ℝ X X)

theorem sub (h : Regular R α m f) (hf : Regular R α m f') :
    Regular R α m (fun x => f x - f' x) :=
  (h.prod hf).linear (ContinuousLinearMap.fst ℝ X X - ContinuousLinearMap.snd ℝ X X)

theorem inv (h : Regular R α m u) (hα : 0 < α) (hn : ∀ x ∈ disk n R, u x ≠ 0) :
    Regular R α m (fun x => (u x)⁻¹) :=
  h.post (P:=fun z => z⁻¹) hα (fun x hx => contDiffAt_id.inv (hn x hx))

theorem div (h : Regular R α m u) (hv : Regular R α m v) (hα : 0 < α)
    (hn : ∀ x ∈ disk n R, v x ≠ 0) : Regular R α m (fun x => u x / v x) :=
  (h.mul (hv.inv hα hn) hα).congr fun _ _ => (div_eq_mul_inv _ _).symm

theorem sum {J : Type} {T : J → E n → X} (ha : α ≤ 1) (s : Finset J)
    (ht : ∀ j, Regular R α m (T j)) : Regular R α m (fun x => ∑ j ∈ s, T j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using regular_smooth (n:=n) (R:=R) (f:=fun _ => (0:X)) ha (fun _ _ => contDiffAt_const) m
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (ht a).add ih

theorem clm [FiniteDimensional ℝ X] (ha : α ≤ 1)
    (he : ∀ a, Regular R α m (fun x => L x a)) : Regular R α m L := by
  let b := Module.finBasis ℝ X
  let e (j : Fin (Module.finrank ℝ X)) := (b.coord j).toContinuousLinearMap
  let S (j : Fin (Module.finrank ℝ X)) := fun x => (e j).smulRight (L x (b j))
  have hs (j : Fin (Module.finrank ℝ X)) : Regular R α m (S j) :=
    (he (b j)).linear (ContinuousLinearMap.smulRightL ℝ ℝ ℝ X Y (e j))
  refine (sum ha Finset.univ hs).congr ?_
  intro x _
  apply ContinuousLinearMap.ext
  intro z
  change ContinuousLinearMap.apply ℝ Y z (∑ j, S j x) = _
  rw [map_sum]
  have hb := congrArg (L x) (b.sum_repr z)
  rw [map_sum] at hb
  simp_rw [map_smul] at hb
  exact hb

theorem grad (h : Regular R α (m+2) u) (hR : 0 < R) (hc : C2 R u) :
    Regular R α (m+1) (fderiv ℝ u) := h.diff hR (fun _ hx => hc.diff hx)

theorem hess (h : Regular R α (m+2) u) (hR : 0 < R) (hc : C2 R u) :
    Regular R α m (D2 u) := (h.grad hR hc).diff hR (fun _ hx => hc.diffD hx)

theorem of_hess (ha : α ≤ 1) (hc : C2 R u) (h : Regular R α m (D2 u)) :
    Regular R α (m+2) u :=
  ⟨holds_c1 ha (disk_compact n R) (fun _ hx => (hc _ hx).of_le (by norm_num)),fderiv ℝ u,
   ⟨holds_c1 ha (disk_compact n R) (fun _ hx => (hc _ hx).fderiv_right (by norm_num)),D2 u,h,
    fun _ hx => (hc.diffD hx).hasFDerivAt.hasFDerivWithinAt⟩,
   fun _ hx => (hc.diff hx).hasFDerivAt.hasFDerivWithinAt⟩

end Regular


end CapillaryLp.DiskSpace

