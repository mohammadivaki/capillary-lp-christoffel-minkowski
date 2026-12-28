import CapillaryLp.FrozenOperator

/-! # Uniform Hölder bounds and the norm on the closed ball -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff Matrix.Norms.Elementwise

namespace CapillaryLp.DiskSpace.LLN

open HolderModel

variable {ι : Type} {n m : ℕ} {R : ℝ} {α : ℝ≥0}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]


private theorem holder_norm_bound {v : ι → H n R α X}
    (hu : Uniform α (fun i => raw (v i)) (disk n R)) :
    ∃ B : ℝ, ∀ i, ‖v i‖ ≤ B := by
  obtain ⟨K,M,h⟩ := hu
  refine ⟨M + (K:ℝ),fun i => ?_⟩
  refine HolderSpace.norm_le_of_norm_le_of_holderWith M.coe_nonneg ?_ ?_
  · intro p
    rw [← raw_coe]
    exact (h i).2 p p.property
  · intro p q
    rw [← raw_coe (v i) p,← raw_coe (v i) q]
    exact (h i).1 p p.property q q.property

theorem uniform_build_norm [CompleteSpace X] (hR : 0 < R)
    {v : ι → (build n R α m X).Carrier}
    (hu : UniformRegular R α m (fun i => raw ((build n R α m X).store (v i)))) :
    ∃ B : ℝ, ∀ i, ‖v i‖ ≤ B := by
  induction m generalizing X with
  | zero => exact holder_norm_bound (v:=v) hu
  | succ m ih =>
    let N := build n R α m (E n →L[ℝ] X)
    change ι → ↥N.compatible at v
    obtain ⟨B,hB⟩ := holder_norm_bound (v:=fun i => (v i).val.1) hu.uniform
    obtain ⟨C,hC⟩ := ih (v:=fun i => (v i).val.2)
      (hu.derivative hR (L:=fun i => raw (N.store (v i).val.2)) (fun i => (v i).property))
    refine ⟨max B C,fun i => ?_⟩
    change ‖(v i).val‖ ≤ max B C
    rw [Prod.norm_def]
    exact max_le_max (hB i) (hC i)

end CapillaryLp.DiskSpace.LLN
