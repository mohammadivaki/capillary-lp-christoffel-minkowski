import CapillaryLp.Secants

/-! # Evaluation and reconstruction of uniformly Hölder multilinear functions -/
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

namespace Uniform

variable [FiniteDimensional ℝ X] {L : ι → E n → X →L[ℝ] Y}

theorem map (h : Uniform α F (disk n R)) {P : X → Y} (hp : ContDiff ℝ ∞ P) :
    Uniform α (fun i x => P (F i x)) (disk n R) := by
  obtain ⟨K,hK,hm⟩ := h.image_compact
  exact h.map_compact hK hm (fun _ _ => hp.contDiffAt)

theorem plus (h : Uniform α F (disk n R)) (h' : Uniform α H (disk n R)) :
    Uniform α (fun i x => F i x + H i x) (disk n R) :=
  (h.prod h').map (P:=fun z => z.1 + z.2) (contDiff_fst.add contDiff_snd)

theorem linear (h : Uniform α F (disk n R)) (P : X →L[ℝ] Y) :
    Uniform α (fun i x => P (F i x)) (disk n R) := h.map P.contDiff

variable [FiniteDimensional ℝ Y]

theorem ap (h : Uniform α L (disk n R)) (h' : Uniform α F (disk n R)) :
    Uniform α (fun i x => L i x (F i x)) (disk n R) :=
  (h.prod h').map (P:=fun z => z.1 z.2) (contDiff_fst.clm_apply contDiff_snd)

theorem eval (h : Uniform α L (disk n R)) (a : X) :
    Uniform α (fun i x => L i x a) (disk n R) :=
  h.linear (ContinuousLinearMap.apply ℝ Y a)

theorem sum {J : Type} {S : J → ι → E n → X} (s : Finset J)
    (ht : ∀ j, Uniform α (S j) (disk n R)) :
    Uniform α (fun i x => ∑ j ∈ s, S j i x) (disk n R) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,fun _ => ⟨HolderOnWith.of_dist_le (by simp),by simp⟩⟩
  | @insert a s ha ih => simpa only [Finset.sum_insert ha] using (ht a).plus ih

theorem clm (he : ∀ a, Uniform α (fun i x => L i x a) (disk n R)) :
    Uniform α L (disk n R) := by
  let b := Module.finBasis ℝ X
  let e (j : Fin (Module.finrank ℝ X)) := (b.coord j).toContinuousLinearMap
  let S (j : Fin (Module.finrank ℝ X)) := fun i x => (e j).smulRight (L i x (b j))
  have hs (j : Fin (Module.finrank ℝ X)) : Uniform α (S j) (disk n R) :=
    (he (b j)).linear (ContinuousLinearMap.smulRightL ℝ ℝ ℝ X Y (e j))
  refine (sum Finset.univ hs).congr ?_
  intro i x _
  apply ContinuousLinearMap.ext
  intro z
  change ContinuousLinearMap.apply ℝ Y z (∑ j, S j i x) = _
  rw [map_sum]
  have hb := congrArg (L i x) (b.sum_repr z)
  rw [map_sum] at hb
  simp_rw [map_smul] at hb
  exact hb

end Uniform


end CapillaryLp.DiskSpace

