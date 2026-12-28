import CapillaryLp.PowerMargin
import CapillaryLp.BilinearRelation

/-! # The norm of the even Hölder space in terms of iterated derivatives -/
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

variable {B : ℝ≥0} {M : HolderModel n R α m ℝ} {N : HolderModel n R α j ℝ}

theorem norm_of_bounds (z : H n R α X) (he : EqOn (raw z) f (disk n R))
    (hf : HolderOnWith B α (iteratedFDerivWithin ℝ 0 f (disk n R)) (disk n R))
    (hb : ∀ x ∈ disk n R, ‖iteratedFDerivWithin ℝ 0 f (disk n R) x‖ ≤ B) :
    ‖z‖ ≤ (B:ℝ) + B := by
  have hh : HolderOnWith B α f (disk n R) := by
    intro x hx y hy
    simpa only [edist_dist,dist_iteratedFDerivWithin_zero] using hf x hx y hy
  refine HolderSpace.norm_le_of_norm_le_of_holderWith B.coe_nonneg ?_ ?_
  · intro p
    rw [← raw_coe,he p.2]
    simpa only [norm_iteratedFDerivWithin_zero] using hb p p.2
  intro p q
  rw [← raw_coe z p,← raw_coe z q,he p.2,he q.2]
  exact hh p p.2 q q.2

theorem build_norm [CompleteSpace X] (hR : 0 < R) (z : (build n R α m X).Carrier)
    (he : EqOn (raw ((build n R α m X).store z)) f (disk n R))
    (hb : ∀ i ≤ m, HolderOnWith B α (iteratedFDerivWithin ℝ i f (disk n R)) (disk n R) ∧
      ∀ x ∈ disk n R, ‖iteratedFDerivWithin ℝ i f (disk n R) x‖ ≤ B) :
    ‖z‖ ≤ (B:ℝ) + B := by
  have hh := hb 0 (Nat.zero_le _)
  induction m generalizing X with
  | zero => exact norm_of_bounds _ he hh.1 hh.2
  | succ m ih =>
    let N := build n R α m (E n →L[ℝ] X)
    change ↥N.compatible at z
    change EqOn (raw z.val.1) f _ at he
    have hu := disk_unique n hR
    have hd : EqOn (raw (N.store z.val.2)) (fderivWithin ℝ f (disk n R)) (disk n R) :=
      fun x hx => (((z.property x hx).congr he.symm (he.symm hx)).fderivWithin (hu _ hx)).symm
    have hc (i : ℕ) (hi : i ≤ m) :
        HolderOnWith B α (iteratedFDerivWithin ℝ i (fderivWithin ℝ f (disk n R)) (disk n R))
          (disk n R) ∧ ∀ x ∈ disk n R,
          ‖iteratedFDerivWithin ℝ i (fderivWithin ℝ f (disk n R)) (disk n R) x‖ ≤ B := by
      obtain ⟨hl,hn⟩ := hb (i+1) (by omega)
      constructor
      · intro x hx y hy
        have ha := hl x hx y hy
        rw [iteratedFDerivWithin_succ_eq_comp_right hu hx,
          iteratedFDerivWithin_succ_eq_comp_right hu hy,Function.comp_apply,Function.comp_apply,
          edist_dist,LinearIsometryEquiv.dist_map] at ha
        rwa [edist_dist]
      intro x hx
      rw [norm_iteratedFDerivWithin_fderivWithin hu hx]
      exact hn x hx
    change ‖z.val‖ ≤ _
    rw [Prod.norm_def]
    exact max_le (norm_of_bounds _ he hh.1 hh.2) (ih _ hd hc (hc 0 (Nat.zero_le _)))

end HolderModel

end CapillaryLp.DiskSpace

