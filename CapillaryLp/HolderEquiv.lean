import CapillaryLp.ClosedRelation

/-! # Multiplication by a positive smooth even function -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

namespace HolderModel

variable (M : HolderModel n R α m ℝ)


theorem multiply (hr : RangeCondition R α) (hu : Smooth R u)
    (hp : Positive R u) (he : EvenOn R u) :
    ∃ L : M.Even ≃L[ℝ] M.Even, ∀ v, EqOn (M.function (L v))
      (fun x => u x * M.function v x) (disk n R) := by
  let P (x : disk n R) := u x • M.atPoint x
  have hc := regular_smooth hr.high.le hu m
  have ht (v z : M.Even) : (∀ x, P x v = M.atPoint x z) ↔
      EqOn (M.function z) (fun x => u x * M.function v x) (disk n R) := by
    have hb (x : disk n R) : P x v = u x * M.function v x := by
      change u x * M.atPoint x v = _
      rw [atPoint_apply]
    simp only [hb,atPoint_apply]
    exact ⟨fun h x hx => (h ⟨x,hx⟩).symm,fun h x => (h x.2).symm⟩
  suffices hh : ∃ L : M.Even ≃L[ℝ] M.Even, ∀ v x, P x v = M.atPoint x (L v) by
    obtain ⟨L,hL⟩ := hh
    exact ⟨L,fun v => (ht _ _).mp (hL v)⟩
  apply relation_iso
  · intro v
    obtain ⟨z,hz⟩ := M.of_even hr.low (hc.mul (M.function_reg v) hr.low)
      (fun x hx => by rw [he x hx,M.parity v x hx])
    exact ⟨z,(ht _ _).mpr hz,fun y hy => M.ext_even hr.pos (((ht _ _).mp hy).trans hz.symm)⟩
  intro z
  obtain ⟨v,hv⟩ := M.of_even hr.low ((M.function_reg z).div hc hr.low (fun _ hx => (hp _ hx).ne'))
    (fun x hx => by rw [he x hx,M.parity z x hx])
  have hh : EqOn (M.function z) (fun x => u x * M.function v x) (disk n R) := by
    intro x hx
    simp only [hv hx,mul_div_cancel₀ _ (hp _ hx).ne']
  refine ⟨v,(ht _ _).mpr hh,fun y hy => M.ext_even hr.pos ?_⟩
  intro x hx
  exact mul_left_cancel₀ (hp _ hx).ne' ((((ht _ _).mp hy) hx).symm.trans (hh hx))

theorem representative (hr : RangeCondition R α) (hm : 2 ≤ m) (v : M.Even) :
    ∃ u : E n → ℝ, C2 R u ∧ Regular R α m u ∧ EvenOn R u ∧
      EqOn (M.function v) u (disk n R) := by
  obtain ⟨u,hc,he,hu⟩ := (M.function_reg v).extension hr.pos hr.low
  refine ⟨u,fun _ _ => (hc.of_le (by exact_mod_cast hm : (2:WithTop ℕ∞) ≤ m)).contDiffAt,
    hu,?_,he.symm⟩
  intro x hx
  rw [he (show -x ∈ disk n R by simpa using hx),he hx,M.parity v x hx]

end HolderModel


end CapillaryLp.DiskSpace

