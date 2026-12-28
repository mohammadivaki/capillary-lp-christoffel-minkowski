import CapillaryLp.BoundaryLift

/-! # Reduction to the homogeneous Robin condition -/
noncomputable section

open Set Metric Filter Topology TauCeti
open scoped NNReal RealInnerProductSpace ContDiff

namespace CapillaryLp.DiskSpace

variable {ι : Type} {n : ℕ} {R : ℝ} {α : ℝ≥0} {x y : E n}
    {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f f' : E n → X} {g : E n → Y} {D : E n → E n →L[ℝ] X} {m j : ℕ}
    {u v : E n → ℝ} {a b : E n}

open Matrix HolderModel
open scoped Matrix.Norms.Elementwise

variable {A : E n → DualMat n} {B : E n → ℝ} {k : ℕ}


structure HomogeneousIso (R : ℝ) (α : ℝ≥0) (m : ℕ) (A : E n → DualMat n) : Prop where
  kernel : ∀ u, C2 R u → EvenOn R u → Robin R u →
    EqOn (linearOp A u) 0 (disk n R) → EqOn u 0 (disk n R)
  solve : ∀ f, Regular R α m f → EvenOn R f → ∃ u,
    C2 R u ∧ Regular R α (m+2) u ∧ EvenOn R u ∧ Robin R u ∧ EqOn (linearOp A u) f (disk n R)

theorem HomogeneousIso.full (h : HomogeneousIso R α m A) (hr : RangeCondition R α)
    (hd : OperatorData R A B) : InverseData R α m A B := by
  refine ⟨hd,?_,?_⟩
  · intro f g hf he hg hg'
    obtain ⟨v,hv,hv',he',hb⟩ := hd.lift hr hg hg'
    have hc := hd.linear_even hr.pos hv he'
    obtain ⟨u,hu,hu',heu,hr',hl⟩ := h.solve _
      (hf.sub (hd.linear_reg hr hv hv'))
      (fun x hx => by rw [he x hx,hc x hx])
    refine ⟨u+v,fun _ hx => (hu _ hx).add (hv _ hx),hu'.add hv',
      fun x hx => by rw [Pi.add_apply,Pi.add_apply,heu x hx,he' x hx],?_,?_⟩
    · intro x hx
      have hh : A x (Hess u x) = f x - A x (Hess v x) := hl hx
      rw [linearOp,Hess_add (hu _ hx) (hv _ hx),map_add,hh,sub_add_cancel]
    intro x hx
    have hm := mem_disk.mpr hx.le
    rw [← hb x hx,boundaryOp,boundaryOp,fderiv_add (hu.diff hm) (hv.diff hm)]
    simp [hr' x hx]
  intro u v hu hv he he' hl hb
  have hc : C2 R (u-v) := fun _ hx => (hu _ hx).sub (hv _ hx)
  have he'' : EvenOn R (u-v) := fun x hx => by rw [Pi.sub_apply,Pi.sub_apply,he _ hx,he' _ hx]
  have hr' : Robin R (u-v) := by
    intro x hx
    have hm := mem_disk.mpr hx.le
    have hh := mul_left_cancel₀ (hd.pos _ hm).ne' (show B x * _ = B x * _ from hb x hx)
    rw [fderiv_sub (hu.diff hm) (hv.diff hm)]
    change fderiv ℝ u x x - fderiv ℝ v x x = u x - v x
    linarith
  have hz : EqOn (linearOp A (u-v)) 0 (disk n R) := by
    intro x hx
    rw [linearOp,Hess_sub (hu _ hx) (hv _ hx),map_sub]
    exact sub_eq_zero.mpr (hl hx)
  exact fun _ hx => sub_eq_zero.mp (h.kernel _ hc he'' hr' hz hx)


end CapillaryLp.DiskSpace

