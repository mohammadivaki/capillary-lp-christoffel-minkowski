import CapillaryLp.MotionQuotient

/-! # The change of the Hessian under a variation of the disk -/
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

variable {V : E n → E n}

variable {U : ι → E n → ℝ} {A : E n → DualMat n}
open Matrix
open scoped Matrix.Norms.Elementwise


def motionError (Φ : ℝ → E n → E n) (u : E n → ℝ) (t : ℝ) (x : E n) :=
  t⁻¹ • (D2 (u ∘ Φ t) x - D2 u (Φ t x))

namespace Moves

variable (h : Moves R r Φ V)
include h

theorem error_bound (hr : RangeCondition R α) (ht : ∀ i, T i ∈ Ioc 0 r)
    (hu : C2 R u) (hf : Regular R α 2 u) :
    Uniform α (fun i => motionError Φ u (T i)) (disk n R) := by
  have hi (i) := Ioc_subset_Icc_self (ht i)
  have hg := uniform_slice hr.low hi (h.pre (hf.grad hr.pos hu).holds)
  have hh := uniform_slice hr.low hi (h.pre (hf.hess hr.pos hu).holds)
  have hw := uniform_slice hr.low hi (h.isJoint.spatial.holder hr.high.le)
  have hd := h.isJoint.spatial.delta hr ht
  have he := h.isJoint.spatial.spatial.delta hr ht
  apply Uniform.clm
  intro a
  apply Uniform.clm
  intro b
  have h₁ := (hh.ap (hd.eval a)).ap (hw.eval b)
  have h₂ := (hh.eval a).ap (hd.eval b)
  have h₃ := hg.ap ((he.eval a).eval b)
  refine ((h₁.add h₂).add h₃).congr ?_
  intro i x hx
  have hc : ContDiffAt ℝ 2 (Φ (T i)) x := (h.smooth (hi i) _ hx).of_le (by simp)
  have hz : fderiv ℝ (fderiv ℝ (id : E n → E n)) x = 0 := by
    simp_rw [show fderiv ℝ (id : E n → E n) = fun _ => ContinuousLinearMap.id ℝ _
      from funext (fun _ => fderiv_id)]
    simp
  simp [quotient,h.zero,motionError,hz,D2_comp (hu _ (h.maps _ (hi i) hx)) hc,D2V]
  ring

theorem error_eq (hu : C2 R u) (ht : t ∈ Icc 0 r) (hx : x ∈ disk n R)
    (A : E n → DualMat n) :
    linearOp A (sec Φ u t) x = t⁻¹ * (linearOp A u (Φ t x) - linearOp A u x) -
      (t⁻¹ • (A (Φ t x) - A x)) (Hess u (Φ t x)) + A x (matOf n (motionError Φ u t x)) := by
  rw [linearOp,sec,Hess_smul (u:=u ∘ Φ t - u) ((h.compose hu ht _ hx).sub (hu _ hx)),
    Hess_sub (h.compose hu ht _ hx) (hu _ hx),map_smul,map_sub,motionError,
    map_smul,map_sub,matOf_Hess,matOf_Hess,map_smul,map_sub]
  simp [linearOp]
  ring

end Moves


end CapillaryLp.DiskSpace

