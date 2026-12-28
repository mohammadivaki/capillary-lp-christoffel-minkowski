import CapillaryLp.LLNObliqueDirichlet

/-! # Evaluation and reconstruction of families of linear maps in Hölder spaces -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

variable {F H : ι → E n → X} {G : ι → E n → Y}
    {r t : ℝ} {T : ι → ℝ} {Φ : ℝ → E n → E n}

namespace UniformRegular

variable [FiniteDimensional ℝ X] {L : ι → E n → X →L[ℝ] Y}

theorem add (h : UniformRegular R α m F) (h' : UniformRegular R α m H) :
    UniformRegular R α m (fun i x => F i x + H i x) :=
  (h.prod h').post (P:=fun z => z.1 + z.2) (contDiff_fst.add contDiff_snd)

theorem sub (h : UniformRegular R α m F) (h' : UniformRegular R α m H) :
    UniformRegular R α m (fun i x => F i x - H i x) :=
  (h.prod h').post (P:=fun z => z.1 - z.2) (contDiff_fst.sub contDiff_snd)

theorem smul {u : ι → E n → ℝ} (h : UniformRegular R α m u) (hf : UniformRegular R α m F) :
    UniformRegular R α m (fun i x => u i x • F i x) :=
  (h.prod hf).post (P:=fun z => z.1 • z.2) (contDiff_fst.smul contDiff_snd)

theorem mul {u v : ι → E n → ℝ} (h : UniformRegular R α m u) (hv : UniformRegular R α m v) :
    UniformRegular R α m (fun i x => u i x * v i x) :=
  (h.prod hv).post (P:=fun z => z.1 * z.2) (contDiff_fst.mul contDiff_snd)

omit [FiniteDimensional ℝ X] in
theorem of_smooth (hr : RangeCondition R α) (hf : Smooth R f) (m : ℕ) :
    UniformRegular R α m (fun _ : ι => f) :=
  fixed (regular_smooth hr.high.le hf m) hr.low

variable [FiniteDimensional ℝ Y]

theorem ap (h : UniformRegular R α m L) (h' : UniformRegular R α m F) :
    UniformRegular R α m (fun i x => L i x (F i x)) :=
  (h.prod h').post (P:=fun z => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd)

theorem eval (h : UniformRegular R α m L) (a : X) :
    UniformRegular R α m (fun i x => L i x a) :=
  h.linear (ContinuousLinearMap.apply ℝ Y a)

theorem sum {J : Type} {S : J → ι → E n → X} (hr : RangeCondition R α) (s : Finset J)
    (ht : ∀ j, UniformRegular R α m (S j)) :
    UniformRegular R α m (fun i x => ∑ j ∈ s, S j i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact by simpa using of_smooth (n:=n) (ι:=ι) (f:=fun _ => (0:X)) hr (fun _ _ => contDiffAt_const) m
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (ht a).add ih

theorem clm (hr : RangeCondition R α) (he : ∀ a, UniformRegular R α m (fun i x => L i x a)) :
    UniformRegular R α m L := by
  let b := Module.finBasis ℝ X
  let e (j : Fin (Module.finrank ℝ X)) := (b.coord j).toContinuousLinearMap
  let S (j : Fin (Module.finrank ℝ X)) := fun i x => (e j).smulRight (L i x (b j))
  have hs (j : Fin (Module.finrank ℝ X)) : UniformRegular R α m (S j) :=
    (he (b j)).linear (ContinuousLinearMap.smulRightL ℝ ℝ ℝ X Y (e j))
  refine (sum hr Finset.univ hs).congr ?_
  intro i x _
  apply ContinuousLinearMap.ext
  intro z
  change ContinuousLinearMap.apply ℝ Y z (∑ j, S j i x) = _
  rw [map_sum]
  have hb := congrArg (L i x) (b.sum_repr z)
  rw [map_sum] at hb
  simp_rw [map_smul] at hb
  exact hb

end UniformRegular


end CapillaryLp.DiskSpace

